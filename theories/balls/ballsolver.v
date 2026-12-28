(*
   The solver on balls, for coefficients in an exact ring

   The coefficients lie in a ring C, the solution in a complete normed algebra E, and
   the computations use balls of type Bt.

   Definitions:
     CoeffVal, CoeffBall, CoeffsSound == coefficients as elements of E and as balls
     BallApprox, ApproxSound == balls enclosing given elements of E
     ivp_data ivp Nmax == the initial value in E and the derivative polynomials computed
         so far, for orders up to Nmax
     prepare ivp Nmax == the data of the problem ivp
     with_start D y0 == the same problem with the initial value y0
     order Nmax w == the order 2 w / 5 of the Taylor polynomials, at most Nmax
     step_size j r == the exponent s of the step size 2^-s = 2^-j h_max
     next_step == the next step and its exponent, if it succeeds
     approx_run D T w N j == the steps until T at the precision w, with order N and step
         sizes 2^-j h_max, and whether they reach T
     raise_prec == repeats approx_run with a higher precision until T is reached
     solve D T k wmax == the precision and the steps until T with their balls, for at
         most k steps and precision at most wmax
     choose_steps D T k wmax == only the precision and the exponents of the steps

   Main results:
     encl_D : the balls enclose the data of the problem
     approx_run_is_run, solve_run, choose_steps_run : the results are runs of the steps
         of next_step
*)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean formalsolution polynomial polyivp transfer normedspace.
Require Import ball ballstep.
Import ListNotations.

Class CoeffVal (C E : Type) := c_val : C -> E.
Class CoeffBall (C Bt : Type) := c_ball : Z -> C -> positive -> Bt.

Class BallApprox (E Bt : Type) := bt_of : Z -> E -> Bt.

Lemma mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n p q :
  (forall a b, R a b -> S b (g a)) -> mrel R n p q -> mrel S n q (mpoly_map g p).
Proof.
  intros G. revert p q. induction n; simpl; auto.
  intros p q F. induction F; simpl; constructor; auto.
Qed.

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

Class CoeffsSound := {
  c_val0 : c_val 0 == 0;
  c_val1 : c_val 1 == 1;
  c_val_add a b : c_val (a + b) == c_val a + c_val b;
  c_val_mul a b : c_val (a * b) == c_val a * c_val b;
  c_ball_inb w : (0 <= w)%Z -> forall c n, inbE w (inject_Q (1 # n) *: c_val c)%V (c_ball w c n) }.

Class ApproxSound := bt_of_inb w : (0 <= w)%Z -> forall x, inbE w x (bt_of w x).
End Sound.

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

Definition prepare {d} (ivp : APIVP (C := C) (d := S d)) Nmax : ivp_data (E := E) ivp Nmax :=
  {| Fis := taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) 0; ord := 0; Fis_ok := eq_refl;
     start := tuple_map c_val ivp.(ivp_y0) |}.

Definition Fis_at {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) N :=
  taylor_lists_from (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) (ord D) (Fis D) N.
Lemma Fis_at_ok {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) N :
  Fis_at D N = taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) N.
Proof. unfold Fis_at. rewrite (Fis_ok D). apply taylor_lists_from_ok. Qed.

Definition extend {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) N : ivp_data ivp Nmax :=
  if Nat.leb N (ord D) then D else {| Fis := Fis_at D N; ord := N; Fis_ok := Fis_at_ok D N; start := start D |}.

Definition with_start {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) (y0 : E^(S d)) : ivp_data ivp Nmax :=
  {| Fis := Fis D; ord := ord D; Fis_ok := Fis_ok D; start := y0 |}.

(* dividing by k! before rounding is more precise than multiplying by a ball for 1/k! *)
Definition ball_y0 {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) w : Bt^(S d) :=
  tuple_map (bt_of w) (start D).
Definition ball_rhs w d (rhs : (PolyExpr C)^(S d)) : (@mpoly Bt (S d))^(S d) :=
  tuple_map (mpoly_map (fun c => c_ball w c 1)) (vecp (fun c : C => c) (S d) rhs).
Definition ball_Fis w d (F : (list (@mpoly C (S d)))^(S d)) : (list (@mpoly Bt (S d)))^(S d) :=
  tuple_map (scale_list (fun k => let n := fact_pos k in fun c => c_ball w c n)) F.
End Data.

(** * The choices of the solver *)
(* None of them matters for correctness; solver_reaches (reach.v) shows that the solver
   reaches T if the solution exists until then. *)
Definition order Nmax w := Nat.min (Z.to_nat (- (- (2 * w) / 5))) Nmax.

Lemma order_le Nmax w : (order Nmax w <= Nmax)%nat.
Proof. unfold order. lia. Qed.

Lemma order_pos Nmax w : (1 <= Nmax)%nat -> (0 < w)%Z -> (1 <= order Nmax w)%nat.
Proof. intros HN W. unfold order. pose proof (Z.div_lt_upper_bound (- (2 * w)) 5 0 ltac:(lia) ltac:(lia)). lia. Qed.

Definition step_size (j : Z) (r : Q) : Z := (Z.log2_up (Qceiling (4 * r)%Q) + j)%Z.

Section Enclosure.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt} `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
Local Open Scope algebra_scope.

Definition value_rel (c : C) (x : E) := SetoidClass.equiv x (c_val c).

Lemma value_rel_ops : value_rel 0 0 /\ value_rel 1 1 /\ (forall a b a' b', value_rel a b -> value_rel a' b' -> value_rel (a + a') (b + b')) /\
  (forall a b a' b', value_rel a b -> value_rel a' b' -> value_rel (a * a') (b * b')).
Proof.
  unfold value_rel. split; [|split; [|split]].
  - rewrite c_val0. reflexivity.
  - rewrite c_val1. reflexivity.
  - intros a b a' b' -> ->. rewrite c_val_add. reflexivity.
  - intros a b a' b' -> ->. rewrite c_val_mul. reflexivity.
Qed.

Variables (w : Z) (w0 : (0 <= w)%Z) (d : nat) (rhs : (PolyExpr C)^(S d)) (Nmax : nat).

Definition pE : (@mpoly E (S d))^(S d) := vecp c_val (S d) rhs.

Lemma enclosure_data :
  encl d pE Nmax w (ball_rhs w d rhs) (ball_Fis w d (taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax)).
Proof.
  destruct value_rel_ops as [R0 [R1 [Radd Rmul]]].
  assert (Rb : forall n c x, value_rel c x -> inbE w (vscale (inject_Q (1 # n)) x) (c_ball w c n)).
  { intros n c x E'. apply (inbE_proper w (vscale (inject_Q (1 # n)) (c_val c))); [|apply c_ball_inb, w0].
    apply vscale_proper; [reflexivity|symmetry; exact E']. }
  assert (P : trel (mrel value_rel (S d)) (vecp (fun c : C => c) (S d) rhs) pE).
  { intros i Hi a b. unfold pE, vecp.
    rewrite (tuple_map_nth _ _ _ _ (PVar 0)), (tuple_map_nth _ _ _ _ (PVar 0)); auto.
    apply (make_poly_rel value_rel R0 R1 Radd Rmul). intros c. unfold value_rel. reflexivity. }
  split.
  - intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (0 : @mpoly C (S d))); auto.
    apply (mrel_map value_rel); [|apply P; auto]. intros c x E'. apply (inbE_proper w (vscale (inject_Q (1 # 1)) x)); [|apply Rb, E'].
    transitivity (vscale 1 x); [apply vscale_proper; [exact Q1|reflexivity]|apply vscale1].
  - intros i Hi. cbv zeta. unfold ball_Fis, taylor_lists. rewrite (tuple_map_nth _ _ _ _ ([] : list (@mpoly C (S d)))); auto.
    destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ 0), T; auto.
    rewrite scale_list_length, taylor_list_length, Nat.sub_diag. cbn [skipn].
    unfold scaled_list. apply (scale_list_rel (fun x c => value_rel c x)).
    { intros k x c E'. cbv zeta. refine (inbE_proper w _ _ _ _ (Rb (fact_pos k) c x E')).
      apply vscale_proper; [symmetry; apply inv_factorial_pos|reflexivity]. }
    apply Forall2_mrel_flip.
    apply (lie_taylor_list_rel value_rel R0 R1 Radd Rmul d _ _ Nmax i P).
Qed.
End Enclosure.

Section Runs.
Context {C : Type} `{RawRingWithOpp (A := C)} {Ev Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox Ev Bt} `{BO : BallOps Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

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

Definition brun w N ss :=
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D N)) (const_order N ss) (ball_y0 D w).

Lemma brun_run w N ss : (N <= Nmax)%nat ->
  brun w N ss = run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) (const_order N ss) (ball_y0 D w).
Proof. intros L. unfold brun. rewrite !Fis_at_ok. apply run_lists, L. Qed.

Definition narrow w (y : Bt^(S d)) : bool :=
  forallb (fun i => Qle_bool (bt_diam w (tuple_nth i y (bt_zero w))) 1) (seq 0 (S d)).

Definition next_step (p : (@mpoly Bt (S d))^(S d)) F w N j (y : Bt^(S d)) : option (Z * Bt^(S d)) :=
  if narrow w y then
    let k := weight_exp w y in
    let r := radius w k p y in
    let s := step_size j r in
    match step_at w r (trunc_error N k r s) F N s y with Some y' => Some (s, y') | None => None end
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

Lemma next_step_lists (D' : ivp_data (E := Ev) ivp Nmax) w N j y : (N <= Nmax)%nat ->
  next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D' N)) w N j y
  = next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y.
Proof. intros L. rewrite !Fis_at_ok, !next_step_ok. cbv zeta. rewrite (step_lists _ _ _ _ _ _ _ L). reflexivity. Qed.

(* The steps until T with order N and step sizes 2^-j h_max.  F and P are the balls for the
   right-hand side and for the polynomials P_(i,n) / n!, n <= N.  In the loop, l are the steps
   so far, last step first, each with its exponent and the ball after it; t is the time in
   units of 2^-w, a the ball at this time, and k the number of steps that are left *)
Definition approx_run (D' : ivp_data (E := Ev) ivp Nmax) (T : Q) (w : Z) (N : nat) (j : Z)
  : nat -> list (Z * Bt^(S d)) -> Z -> Bt^(S d) -> bool * list (Z * Bt^(S d)) :=
  let F := ball_rhs w d ivp.(ivp_rhs) in
  let P := ball_Fis w d (Fis_at D' N) in
  fix loop k l t a :=
    if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev' l) else
    match k with
    | O => (false, rev' l)
    | S k' =>
      match next_step F P w N j a with
      | Some (s, a') => loop k' ((s, a') :: l) (t + Z.shiftl 1 (w - s))%Z a'
      | None => (false, rev' l)
      end
    end.

Lemma approx_run_eq D' T w N j k l t a : approx_run D' T w N j k l t a =
  if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev' l) else
  match k with
  | O => (false, rev' l)
  | S k' =>
    match next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D' N)) w N j a with
    | Some (s, a') => approx_run D' T w N j k' ((s, a') :: l) (t + Z.shiftl 1 (w - s))%Z a'
    | None => (false, rev' l)
    end
  end.
Proof. destruct k; reflexivity. Qed.

Lemma approx_run_order (D' : ivp_data (E := Ev) ivp Nmax) T w N j k : (N <= Nmax)%nat -> forall l t a,
  approx_run D' T w N j k l t a = approx_run D T w N j k l t a.
Proof.
  intros L. induction k as [|k IH]; intros l t a; rewrite !approx_run_eq; [reflexivity|].
  destruct Qle_bool; [reflexivity|]. rewrite !next_step_lists by exact L.
  destruct next_step as [[s a']|]; [apply IH|reflexivity].
Qed.

Definition time (ss : list Z) : Q :=
  Qred (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q ss 0%Q).

(* The next attempt has the precision 3/2 w, at most wmax, and j + 1 if the order was
   already Nmax. D' contains the derivative polynomials computed so far. *)
Definition next_j (w j : Z) : Z := if Nat.eqb (order Nmax w) Nmax then (j + 1)%Z else j.

Fixpoint raise_prec (D' : ivp_data (E := Ev) ivp Nmax) (T : Q) (k : nat) (wmax : Z) (n : nat) (w j : Z)
  : Z * list (Z * Bt^(S d)) :=
  let N := order Nmax w in
  let D1 := extend D' N in
  let '(b, l) := approx_run D1 T w N j k [] 0 (ball_y0 D w) in
  match n with
  | O => (w, l)
  | S n' => if (b || Z.leb wmax w)%bool then (w, l)
            else raise_prec D1 T k wmax n' (Z.min wmax (3 * w / 2)) (next_j w j)
  end.

(* the precision of the first attempt: 20 bits, and one more for every 32 steps of the first
   step size h = 2^-s that fit into T, as an estimate of the bits lost until T *)
Definition start_prec (T : Q) : Z :=
  let y := ball_y0 D 20 in
  let s := step_size 0 (radius 20 (weight_exp 20 y) (ball_rhs 20 d ivp.(ivp_rhs)) y) in
  (20 + Z.max 0 (Qceiling (T * inject_Z (Z.shiftl 1 s) / 32)))%Z.

(* Repeats approx_run, starting with the precision start_prec T and j = 0, until T is reached
   or the precision is wmax; raise_prec is this loop. *)
Definition solve T k wmax : Z * list (Z * Bt^(S d)) :=
  raise_prec D T k wmax (Z.to_nat wmax) (Z.max 0 (Z.min (start_prec T) wmax)) 0.

Definition choose_steps T k wmax : Z * list Z :=
  let '(w, l) := solve T k wmax in (w, map fst l).

Definition last_ball (y : Bt^(S d)) (l : list (Z * Bt^(S d))) := last (map snd l) y.

Lemma last_ball_snoc y l s a : last_ball y (l ++ [(s, a)]) = a.
Proof. unfold last_ball. rewrite map_app. apply last_last. Qed.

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

Lemma approx_run_is_run T w N j : (N <= Nmax)%nat -> forall k l t a,
  is_run w N j (rev l) -> a = last_ball (ball_y0 D w) (rev l) -> is_run w N j (snd (approx_run D T w N j k l t a)).
Proof.
  intros L. induction k as [|k IH]; intros l t a R A; rewrite approx_run_eq; unfold rev'; rewrite <- !rev_alt;
    destruct Qle_bool; try exact R.
  rewrite next_step_lists by exact L.
  destruct next_step as [[s a']|] eqn:G; [|exact R]. rewrite A in G.
  apply IH; cbn [rev]; [|symmetry; apply last_ball_snoc].
  apply is_run_snoc; [exact R|]. cbn [srun]. rewrite G, Z.eqb_refl. reflexivity.
Qed.

Lemma raise_prec_run T k wmax : forall n D' w j, (0 <= w)%Z ->
  let '(w', l) := raise_prec D' T k wmax n w j in (0 <= w')%Z /\ exists j', is_run w' (order Nmax w') j' l.
Proof.
  induction n as [|n IH]; intros D' w j W; cbn [raise_prec]; cbv zeta; rewrite approx_run_order by apply order_le;
    pose proof (approx_run_is_run T w (order Nmax w) j (order_le _ _) k [] 0 (ball_y0 D w) (fun i => ltac:(rewrite firstn_nil; reflexivity)) eq_refl) as R;
    destruct (approx_run D T w _ _ k [] 0 (ball_y0 D w)) as [b l]; cbn [snd] in R; [split; eauto|].
  destruct (b || Z.leb wmax w)%bool eqn:E; [split; eauto|].
  apply orb_false_elim in E. destruct E as [_ E]. apply Z.leb_gt in E.
  apply IH, Z.min_glb; [lia|apply Z.div_pos; lia].
Qed.

Lemma solve_run T k wmax : let '(w, l) := solve T k wmax in (0 <= w)%Z /\ exists j, is_run w (order Nmax w) j l.
Proof. unfold solve. apply raise_prec_run. lia. Qed.

Lemma choose_steps_run T k wmax : let '(w, ss) := choose_steps T k wmax in
  (0 <= w)%Z /\ exists j, srun w (order Nmax w) j ss (ball_y0 D w) <> None.
Proof.
  unfold choose_steps. pose proof (solve_run T k wmax) as R. destruct solve as [w l].
  destruct R as [W [j R]]. split; [exact W|]. exists j. rewrite (is_run_all _ _ _ l R). discriminate.
Qed.

End Runs.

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

Lemma y0_inb w (w0 : (0 <= w)%Z) : start D ∈[w] ball_y0 D w.
Proof.
  intros i Hi a b. unfold ball_y0.
  rewrite (tuple_map_nth _ _ _ _ a) by auto. apply bt_of_inb, w0.
Qed.

End EnclosureData.
