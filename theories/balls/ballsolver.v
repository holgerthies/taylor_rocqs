(* The ball solver for polynomial IVPs y' = p(y), y(0) = y0 with coefficients in an exact
   ring C, over a complete normed algebra E, on a ball type Bt (ball.v).

   C gives the values c_val : C -> E and balls c_ball w c n enclosing c / n, and bt_of w
   encloses a value of E in a ball at precision w.  The derivative polynomials are
   computed over C up to the order needed (Fis_at) and mapped to balls at each precision; they enclose
   the derivative polynomials over E (enclosure_data).  The steps of the solver are chosen
   by next_step / steps / solve on balls only. *)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean formalsolution polynomial polyivp transfer normedspace.
Require Import ball ballstep.
Import ListNotations.

(* the coefficients of C as elements of E and as balls *)
Class CoeffVal (C E : Type) := c_val : C -> E.
Class CoeffBall (C Bt : Type) := c_ball : Z -> C -> positive -> Bt.

(* balls enclosing elements of E *)
Class BallApprox (E Bt : Type) := bt_of : Z -> E -> Bt.

Lemma mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n p q :
  (forall a b, R a b -> S b (g a)) -> mrel R n p q -> mrel S n q (mpoly_map g p).
Proof.
  intros G. revert p q. induction n; simpl; auto.
  intros p q F. induction F; simpl; constructor; auto.
Qed.

(* the same for maps on both sides, and for the lists scaled by scale_list *)
Lemma mrel_map_both {X Y X' Y'} (R : X -> Y -> Prop) (S : X' -> Y' -> Prop) (f : X -> X') (g : Y -> Y') n p q :
  (forall a b, R a b -> S (f a) (g b)) -> mrel R n p q -> mrel S n (mpoly_map f p) (mpoly_map g q).
Proof. intros G. revert p q. induction n; simpl; auto. intros p q F. induction F; simpl; constructor; auto. Qed.

Lemma scale_list_rel {X Y X' Y'} (R : X -> Y -> Prop) (S : X' -> Y' -> Prop) (f : nat -> X -> X') (g : nat -> Y -> Y') n l l' :
  (forall k a b, R a b -> S (f k a) (g k b)) -> Forall2 (mrel R n) l l' -> Forall2 (mrel S n) (scale_list f l) (scale_list g l').
Proof.
  intros G F. induction F as [|p q l l' Hp F IH]; cbn [scale_list]; constructor; auto.
  rewrite (Forall2_length F). apply (mrel_map_both R); auto.
Qed.

Lemma Forall2_mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n l l' :
  (forall a b, R a b -> S b (g a)) -> Forall2 (mrel R n) l l' ->
  Forall2 (mrel S n) l' (map (mpoly_map g) l).
Proof. intros G F. induction F; constructor; auto. apply (mrel_map R); auto. Qed.

Lemma Forall2_mrel_flip {X Y} (R : X -> Y -> Prop) n l l' :
  Forall2 (mrel R n) l l' -> Forall2 (mrel (fun y x => R x y) n) l' l.
Proof.
  intros F. induction F as [|p q l l' Hp F IH]; constructor; auto. clear -Hp.
  revert p q Hp. induction n; simpl; auto. intros p q Hp. induction Hp; constructor; auto.
Qed.

Section Sound.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt} `{BA : !BallApprox E Bt}.

(* c_val is a ring homomorphism and the balls enclose the values *)
Class CoeffsSound := {
  c_val0 : c_val 0 == 0;
  c_val1 : c_val 1 == 1;
  c_val_add a b : c_val (a + b) == c_val a + c_val b;
  c_val_mul a b : c_val (a * b) == c_val a * c_val b;
  c_ball_inb w : (0 <= w)%Z -> forall c n, inbE w (vscale (inject_Q (1 # n)) (c_val c)) (c_ball w c n) }.

Class ApproxSound := bt_of_inb w : (0 <= w)%Z -> forall x, inbE w x (bt_of w x).
End Sound.

(* The initial value of an IVP in E, and its derivative polynomials over C up to order ord.
   The solver uses orders up to Nmax; it computes the polynomials of order above ord when it
   needs them (Fis_at) *)
Record ivp_data {C : Type} `{RawRingWithOpp (A := C)} {E : Type} {d} (ivp : APIVP (C := C) (d := S d)) (Nmax : nat) := {
  Fis : (list (@mpoly C (S d)))^(S d);
  ord : nat;
  Fis_ok : Fis = taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) ord;
  start : E^(S d) }.
Arguments Fis {C _ _ _ E d ivp Nmax}.
Arguments ord {C _ _ _ E d ivp Nmax}.
Arguments Fis_ok {C _ _ _ E d ivp Nmax}.
Arguments start {C _ _ _ E d ivp Nmax}.

Section Data.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CV : CoeffVal C E} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt}.

(* no derivative polynomials computed yet *)
Definition prepare {d} (ivp : APIVP (C := C) (d := S d)) Nmax : ivp_data (E := E) ivp Nmax :=
  {| Fis := taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) 0; ord := 0; Fis_ok := eq_refl;
     start := tuple_map c_val ivp.(ivp_y0) |}.

(* the derivative polynomials of order exactly N *)
Definition Fis_at {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) N :=
  taylor_lists_from (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) (ord D) (Fis D) N.
Lemma Fis_at_ok {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) N :
  Fis_at D N = taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) N.
Proof. unfold Fis_at. rewrite (Fis_ok D). apply taylor_lists_from_ok. Qed.

(* the same data with the derivative polynomials up to order at least N *)
Definition extend {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) N : ivp_data ivp Nmax :=
  if Nat.leb N (ord D) then D else {| Fis := Fis_at D N; ord := N; Fis_ok := Fis_at_ok D N; start := start D |}.

(* the same IVP from the initial value y0 *)
Definition with_start {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) (y0 : E^(S d)) : ivp_data ivp Nmax :=
  {| Fis := Fis D; ord := ord D; Fis_ok := Fis_ok D; start := y0 |}.

(* the initial balls, the right-hand side and the derivative polynomials divided by k! at
   precision w; dividing before rounding is more precise than multiplying by a ball for 1/k! *)
Definition ball_y0 {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) w : Bt^(S d) :=
  tuple_map (bt_of w) (start D).
Definition ball_rhs w d (rhs : (PolyExpr C)^(S d)) : (@mpoly Bt (S d))^(S d) :=
  tuple_map (mpoly_map (fun c => c_ball w c 1)) (vecp (fun c : C => c) (S d) rhs).
Definition ball_Fis w d (F : (list (@mpoly C (S d)))^(S d)) : (list (@mpoly Bt (S d)))^(S d) :=
  tuple_map (scale_list (fun k => let n := fact_pos k in fun c => c_ball w c n)) F.
End Data.

(* The choices of the solver.  None of them matters for correctness; solver_reaches (reach.v)
   shows that every run succeeds at a large enough precision w.
   - order: the Taylor polynomials have order w / 3 (rounded up), but at most Nmax;
   - halvings: the step sizes are h = 2^-j h_max with j = halvings Nmax w.  j = 0 as long as the
     order is w / 3 and w >= 11 (halvings_nonneg).  If the order is only Nmax, h is halved for
     every Nmax + 1 further bits. *)
Definition order Nmax w := Nat.min (Z.to_nat (- (- w / 3))) Nmax.

Lemma order_le Nmax w : (order Nmax w <= Nmax)%nat.
Proof. unfold order. lia. Qed.

Lemma order_pos Nmax w : (1 <= Nmax)%nat -> (0 < w)%Z -> (1 <= order Nmax w)%nat.
Proof. intros HN W. unfold order. pose proof (Z.div_lt_upper_bound (- w) 3 0 ltac:(lia) ltac:(lia)). lia. Qed.

Definition halvings Nmax (w : Z) : Z := (- (- w / (Z.of_nat (order Nmax w) + 1)) - 3)%Z.

Lemma halvings_nonneg Nmax w : (11 <= w)%Z -> (0 <= halvings Nmax w)%Z.
Proof.
  intros W. unfold halvings. set (n := Z.of_nat (order Nmax w)).
  assert (n0 : (0 <= n)%Z) by lia.
  assert (n3 : (3 * n <= w + 2)%Z).
  { pose proof (Z.div_mod (- w) 3 ltac:(lia)). pose proof (Z.mod_pos_bound (- w) 3 ltac:(lia)). unfold n, order. lia. }
  pose proof (Z.div_lt_upper_bound (- w) (n + 1) (- 2) ltac:(lia) ltac:(lia)). lia.
Qed.

(* the exponent s of the step size 2^-s = 2^-j h_max, where r = 4 M / rho and h_max = rho / (16 M)
   (4 r <= 1 / h) is rounded down to a power of 2 *)
Definition step_size (j : Z) (r : Q) : Z := (Z.log2_up (Qceiling (4 * r)%Q) + j)%Z.

(* the balls enclose the polynomials over E *)
Section Enclosure.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt} `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
Local Open Scope algebra_scope.

Definition Rv (c : C) (x : E) := SetoidClass.equiv x (c_val c).

Lemma Rv_ops : Rv 0 0 /\ Rv 1 1 /\ (forall a b a' b', Rv a b -> Rv a' b' -> Rv (a + a') (b + b')) /\
  (forall a b a' b', Rv a b -> Rv a' b' -> Rv (a * a') (b * b')).
Proof.
  unfold Rv. split; [|split; [|split]].
  - rewrite c_val0. reflexivity.
  - rewrite c_val1. reflexivity.
  - intros a b a' b' -> ->. rewrite c_val_add. reflexivity.
  - intros a b a' b' -> ->. rewrite c_val_mul. reflexivity.
Qed.

Variables (w : Z) (w0 : (0 <= w)%Z) (d : nat) (rhs : (PolyExpr C)^(S d)) (Nmax : nat).

(* the right-hand side over E *)
Definition pE : (@mpoly E (S d))^(S d) := vecp c_val (S d) rhs.

Lemma enclosure_data :
  encl d pE Nmax w (ball_rhs w d rhs) (ball_Fis w d (taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax)).
Proof.
  destruct Rv_ops as [R0 [R1 [Radd Rmul]]].
  assert (Rb : forall n c x, Rv c x -> inbE w (vscale (inject_Q (1 # n)) x) (c_ball w c n)).
  { intros n c x E'. apply (inbE_proper w (vscale (inject_Q (1 # n)) (c_val c))); [|apply c_ball_inb, w0].
    apply vscale_proper; [reflexivity|symmetry; exact E']. }
  assert (P : trel (mrel Rv (S d)) (vecp (fun c : C => c) (S d) rhs) pE).
  { intros i Hi a b. unfold pE, vecp.
    rewrite (tuple_map_nth _ _ _ _ (PVar 0)), (tuple_map_nth _ _ _ _ (PVar 0)); auto.
    apply (make_poly_rel Rv R0 R1 Radd Rmul). intros c. unfold Rv. reflexivity. }
  split.
  - intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (0 : @mpoly C (S d))); auto.
    apply (mrel_map Rv); [|apply P; auto]. intros c x E'. apply (inbE_proper w (vscale (inject_Q (1 # 1)) x)); [|apply Rb, E'].
    transitivity (vscale 1 x); [apply vscale_proper; [exact Q1|reflexivity]|apply vscale1].
  - intros i Hi. unfold ball_Fis, taylor_lists. rewrite (tuple_map_nth _ _ _ _ ([] : list (@mpoly C (S d)))); auto.
    destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ 0), T; auto.
    unfold scaled_list. apply (scale_list_rel (fun x c => Rv c x)).
    { intros k x c E'. cbv zeta. refine (inbE_proper w _ _ _ _ (Rb (fact_pos k) c x E')).
      apply vscale_proper; [symmetry; apply inv_factorial_pos|reflexivity]. }
    apply Forall2_mrel_flip.
    apply (lie_taylor_list_rel Rv R0 R1 Radd Rmul d _ _ Nmax i P).
Qed.
End Enclosure.

Section Runs.
Context {C : Type} `{RawRingWithOpp (A := C)} {Ev Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox Ev Bt} `{BO : BallOps Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

(* a step of order N only uses the derivative polynomials up to order N *)
Lemma step_lists f w p N n s y : (N <= n)%nat ->
  step w p (ball_Fis w d (taylor_lists f N)) N s y = step w p (ball_Fis w d (taylor_lists f n)) N s y.
Proof.
  intros L. unfold step, step_at. cbv zeta. destruct (_ && _ && _)%bool; [|reflexivity]. f_equal.
  apply (tuple_nth_eq _ _ (bt_zero w)). intros i Hi.
  destruct (seq_to_tuple _ _) as [t T] in |- *. destruct (seq_to_tuple _ _) as [t' T'] in |- *. cbn [proj1_sig].
  rewrite T, T' by exact Hi. f_equal. f_equal.
  unfold ball_Fis. rewrite !(tuple_map_nth _ _ _ _ ([] : list (@mpoly C (S d)))) by exact Hi.
  rewrite !taylor_lists_nth, !scale_list_length, !taylor_list_length, !scale_list_skipn by exact Hi. f_equal.
  rewrite <- (taylor_list_skipn _ _ n N L). rewrite Nat.sub_diag. cbn [skipn]. f_equal.
Qed.

(* the steps with the exponents ss, all of order N *)
Definition const_order (N : nat) (ss : list Z) : list (nat * Z) := map (pair N) ss.

Lemma const_order_snd N ss : map snd (const_order N ss) = ss.
Proof. unfold const_order. rewrite map_map. apply map_id. Qed.

Lemma const_order_ok M N ss : (N <= M)%nat -> orders_ok M (const_order N ss).
Proof. intros L. apply Forall_map, Forall_forall. intros s _. exact L. Qed.

Lemma run_lists f w p N n ss : (N <= n)%nat -> forall y,
  run w p (ball_Fis w d (taylor_lists f N)) (const_order N ss) y = run w p (ball_Fis w d (taylor_lists f n)) (const_order N ss) y.
Proof.
  intros L. induction ss as [|s ss IH]; intros y; [reflexivity|]. cbn [const_order map run]. rewrite (step_lists f w p N n s y L).
  destruct step; [apply IH|reflexivity].
Qed.

(* all steps ss at precision w with order N *)
Definition brun w N ss :=
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D N)) (const_order N ss) (ball_y0 D w).

Lemma brun_run w N ss : (N <= Nmax)%nat ->
  brun w N ss = run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) (const_order N ss) (ball_y0 D w).
Proof. intros L. unfold brun. rewrite !Fis_at_ok. apply run_lists, L. Qed.

(* the radii of the balls y are at most 1 *)
Definition narrow w (y : Bt^(S d)) : bool :=
  forallb (fun i => Z.leb (e (bt_norm w (tuple_nth i y (bt_zero w)))) (Z.shiftl 1 w)) (seq 0 (S d)).

(* The next step from the balls y, with its exponent s: the step of ballstep.v (next_step_ok) of the
   size 2^-j h_max (step_size).  It fails if the radius of a ball is larger than 1, or if the
   step size is below 2^-w.  p and F are the right-hand side and its derivative polynomials;
   the weight exponent and the rate r = 4 M / rho are computed once *)
Definition next_step (p : (@mpoly Bt (S d))^(S d)) F w N j (y : Bt^(S d)) : option (Z * Bt^(S d)) :=
  if narrow w y then
    let k := weight_exp w y in
    let r := radius w k p y in
    let s := step_size j r in
    match step_at w r (trunc N k r s) F N s y with Some y' => Some (s, y') | None => None end
  else None.

Lemma next_step_ok p F w N j y : next_step p F w N j y =
  if narrow w y then
    let s := step_size j (radius w (weight_exp w y) p y) in
    match step w p F N s y with Some y' => Some (s, y') | None => None end
  else None.
Proof. reflexivity. Qed.

Lemma next_step_run p F w N j y s y' : next_step p F w N j y = Some (s, y') ->
  s = step_size j (radius w (weight_exp w y) p y) /\ step w p F N s y = Some y'.
Proof.
  rewrite next_step_ok. destruct narrow; [|discriminate]. cbv zeta.
  destruct step eqn:St; [|discriminate]. intros Hs. injection Hs as <- <-. split; [reflexivity|exact St].
Qed.

(* the run whose steps are those of next_step, with the exponents ss *)
Fixpoint srun w N j (ss : list Z) (y : Bt^(S d)) : option (Bt^(S d)) :=
  match ss with [] => Some y | s :: ss' =>
    match next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y with
    | Some (s', y') => if Z.eqb s' s then srun w N j ss' y' else None
    | None => None end end.

Lemma srun_run w N j ss : forall y r, srun w N j ss y = Some r ->
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) (const_order N ss) y = Some r.
Proof.
  induction ss as [|s ss IH]; intros y r E; [exact E|]. cbn [srun] in E. cbn [const_order map run].
  destruct next_step as [[s' y']|] eqn:St; [|discriminate]. apply next_step_run, proj2 in St.
  destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. rewrite St. apply IH, E.
Qed.

Lemma srun_snoc w N j ss s y : srun w N j (ss ++ [s]) y =
  match srun w N j ss y with Some y' => srun w N j [s] y' | None => None end.
Proof.
  revert y. induction ss as [|s' ss IH]; intros y; cbn [app]; [reflexivity|]. cbn [srun].
  destruct next_step as [[s1 y']|]; [|reflexivity]. destruct Z.eqb; [apply IH|reflexivity].
Qed.

(* The steps until time T at the fixed precision w, with order N and step sizes 2^-j h_max (the
   first algorithm in the paper); w, N and j are arbitrary: l are the steps so far (last step first), each with its exponent s, i.e. size 2^-s,
   and the ball after it; t is the time in units of 2^-w, a the ball at this time, and k the
   number of steps that are left.  The result is true if the steps reach T, and false if there
   are no steps left or a step fails. *)
Fixpoint steps_with p F (T : Q) (w : Z) (N : nat) (j : Z) (k : nat) (l : list (Z * Bt^(S d))) (t : Z) (a : Bt^(S d))
  : bool * list (Z * Bt^(S d)) :=
  if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev' l) else
  match k with
  | O => (false, rev' l)
  | S k' =>
    match next_step p F w N j a with
    | Some (s, a') => steps_with p F T w N j k' ((s, a') :: l) (t + Z.shiftl 1 (w - s)) a'
    | None => (false, rev' l) end
  end.

Definition steps T w N j := steps_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) T w N j.

(* the polynomials up to the order N are enough *)
Lemma steps_with_order (D' : ivp_data (E := Ev) ivp Nmax) T w N j k : (N <= Nmax)%nat -> forall l t a,
  steps_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D' N)) T w N j k l t a = steps T w N j k l t a.
Proof.
  intros L. unfold steps. rewrite !Fis_at_ok. induction k as [|k IH]; intros l t a; cbn [steps_with]; [reflexivity|].
  destruct Qle_bool; [reflexivity|]. rewrite !next_step_ok. destruct narrow; [|reflexivity]. cbv zeta.
  rewrite (step_lists _ _ _ _ _ _ _ L). destruct step; [apply IH|reflexivity].
Qed.

(* the time after steps with the exponents ss *)
Definition time (ss : list Z) : Q :=
  Qred (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q ss 0%Q).

(* the precision after a run at precision w that only reached time t: 3/2 w, or more if the
   part t / T of the way suggests that a run until T needs more (x / 0 = 0 in Q) *)
Definition next_prec (T t : Q) (w : Z) : Z := Z.max (3 * w / 2) (Qceiling (inject_Z w * T / t) + 5).

(* The outer loop (the second algorithm in the paper): the steps from time 0 at precision w, with
   the order and the step sizes chosen by order and halvings; if they do not reach T, again at the
   precision next_prec, at most wmax.  D' contains the derivative polynomials computed so far *)
Fixpoint raise_prec (D' : ivp_data (E := Ev) ivp Nmax) (T : Q) (k : nat) (wmax : Z) (n : nat) (w : Z)
  : Z * list (Z * Bt^(S d)) :=
  let N := order Nmax w in
  let D1 := extend D' N in
  let '(b, l) := steps_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D1 N)) T w N (halvings Nmax w) k [] 0 (ball_y0 D w) in
  match n with
  | O => (w, l)
  | S n' => if (b || Z.leb wmax w)%bool then (w, l)
            else raise_prec D1 T k wmax n' (Z.min wmax (next_prec T (time (map fst l)) w))
  end.

(* the precision of the first attempt: 20 bits, and one more for every 32 steps of the first
   step size h = 2^-s that fit into T, as an estimate of the bits lost until T *)
Definition start_prec (T : Q) : Z :=
  let y := ball_y0 D 20 in
  let s := step_size (halvings Nmax 20) (radius 20 (weight_exp 20 y) (ball_rhs 20 d ivp.(ivp_rhs)) y) in
  (20 + Z.max 0 (Qceiling (T * inject_Z (Z.shiftl 1 s) / 32)))%Z.

(* the precision and the steps until time T with their balls, with at most k steps and
   precision at most wmax *)
Definition solve T k wmax : Z * list (Z * Bt^(S d)) :=
  raise_prec D T k wmax (Z.to_nat wmax) (Z.max 0 (Z.min (start_prec T) wmax)).

(* only the precision and the exponents of the steps *)
Definition choose_steps T k wmax : Z * list Z :=
  let '(w, l) := solve T k wmax in (w, map fst l).

(* the ball after the steps l from the ball y *)
Definition last_ball (y : Bt^(S d)) (l : list (Z * Bt^(S d))) := last (map snd l) y.

Lemma last_ball_snoc y l s a : last_ball y (l ++ [(s, a)]) = a.
Proof. unfold last_ball. rewrite map_app. apply last_last. Qed.

(* the balls of l are those of the run of its steps at precision w *)
Definition is_run w N j (l : list (Z * Bt^(S d))) := forall i,
  srun w N j (map fst (firstn i l)) (ball_y0 D w) = Some (last_ball (ball_y0 D w) (firstn i l)).

Lemma is_run_all w N j l : is_run w N j l ->
  srun w N j (map fst l) (ball_y0 D w) = Some (last_ball (ball_y0 D w) l).
Proof. intros R. rewrite <- (firstn_all l). apply R. Qed.

Lemma is_run_snoc w N j l s a : is_run w N j l ->
  srun w N j [s] (last_ball (ball_y0 D w) l) = Some a -> is_run w N j (l ++ [(s, a)]).
Proof.
  intros R G i. destruct (le_lt_dec i (length l)) as [J|J].
  - rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) J), app_nil_r. apply R.
  - rewrite firstn_all2 by (rewrite length_app; cbn [length]; lia).
    rewrite map_app, last_ball_snoc. cbn [map fst]. rewrite srun_snoc, (is_run_all w N j l R). exact G.
Qed.

Lemma steps_run T w N j : forall k l t a,
  is_run w N j (rev l) -> a = last_ball (ball_y0 D w) (rev l) -> is_run w N j (snd (steps T w N j k l t a)).
Proof.
  unfold steps. induction k as [|k IH]; intros l t a R A; cbn [steps_with]; unfold rev'; rewrite <- !rev_alt;
    destruct Qle_bool; try exact R.
  destruct next_step as [[s a']|] eqn:G; [|exact R]. rewrite A in G.
  apply IH; cbn [rev]; [|symmetry; apply last_ball_snoc].
  apply is_run_snoc; [exact R|]. cbn [srun]. rewrite G, Z.eqb_refl. reflexivity.
Qed.

Lemma raise_prec_run T k wmax : forall n D' w, (0 <= w)%Z ->
  let '(w', l) := raise_prec D' T k wmax n w in (0 <= w')%Z /\ is_run w' (order Nmax w') (halvings Nmax w') l.
Proof.
  induction n as [|n IH]; intros D' w W; cbn [raise_prec]; cbv zeta; rewrite steps_with_order by apply order_le;
    pose proof (steps_run T w (order Nmax w) (halvings Nmax w) k [] 0 (ball_y0 D w) (fun j => ltac:(rewrite firstn_nil; reflexivity)) eq_refl) as R;
    destruct (steps T w _ _ k [] 0 (ball_y0 D w)) as [b l]; cbn [snd] in R; [split; auto|].
  destruct (b || Z.leb wmax w)%bool eqn:E; [split; auto|].
  apply orb_false_elim in E. destruct E as [_ E]. apply Z.leb_gt in E.
  apply IH, Z.min_glb; [lia|]. unfold next_prec. pose proof (Z.div_pos (3 * w) 2). lia.
Qed.

(* the balls of solve are those of the run of its steps at its precision *)
Lemma solve_run T k wmax : let '(w, l) := solve T k wmax in (0 <= w)%Z /\ is_run w (order Nmax w) (halvings Nmax w) l.
Proof. unfold solve. apply raise_prec_run. lia. Qed.

(* the steps of choose_steps run at its precision *)
Lemma choose_steps_run T k wmax : let '(w, ss) := choose_steps T k wmax in
  (0 <= w)%Z /\ srun w (order Nmax w) (halvings Nmax w) ss (ball_y0 D w) <> None.
Proof.
  unfold choose_steps. pose proof (solve_run T k wmax) as R. destruct solve as [w l].
  destruct R as [W R]. split; [exact W|]. rewrite (is_run_all _ _ _ l R). discriminate.
Qed.

End Runs.

(* the balls enclose the data of an IVP *)
Section EnclosureData.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BA : !BallApprox E Bt} `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

Lemma encl_D w (w0 : (0 <= w)%Z) :
  encl (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) Nmax w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)).
Proof. rewrite Fis_at_ok. apply enclosure_data; auto. Qed.

Lemma y0_inb w (w0 : (0 <= w)%Z) : trel (inbE w) (start D) (ball_y0 D w).
Proof.
  intros i Hi a b. unfold ball_y0.
  rewrite (tuple_map_nth _ _ _ _ a) by auto. apply bt_of_inb, w0.
Qed.

End EnclosureData.
