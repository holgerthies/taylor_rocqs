(* The ball solver for polynomial IVPs y' = p(y), y(0) = y0 with coefficients in an exact
   ring C, over a complete normed algebra E, on a ball type Bt (algebraball.v).

   C gives the values c_val : C -> E and enclosing balls c_ball w : C -> Bt, and bt_of w
   encloses a value of E in a ball at precision w.  The derivative polynomials are
   computed over C up to the order needed (Fis_at) and mapped to balls at each precision; they enclose
   the derivative polynomials over E (enclosure_data).  The steps of the solver are chosen
   by step_size / steps / solve on balls only. *)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import qpower algebra archimedean tuple polynomial polyivp liederiv formalsolution coqreals.
Require Import normedspace normedalgebra transfer ball algebraball ballstep.
Import ListNotations.

(* the coefficients of C as elements of E and as balls *)
Class CoeffVal (C E : Type) := c_val : C -> E.
Class CoeffBall (C Bt : Type) := c_ball : Z -> C -> Bt.

(* balls enclosing elements of E *)
Class BallApprox (E Bt : Type) := bt_of : Z -> E -> Bt.

(* coefficientwise map of multivariate polynomials *)
Fixpoint mpoly_map {X Y} (g : X -> Y) {n} : @mpoly X n -> @mpoly Y n :=
  match n return @mpoly X n -> @mpoly Y n with
  | O => g
  | S n => map (mpoly_map g)
  end.

Lemma mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n p q :
  (forall a b, R a b -> S b (g a)) -> mrel R n p q -> mrel S n q (mpoly_map g p).
Proof.
  intros G. revert p q. induction n; simpl; auto.
  intros p q F. induction F; simpl; constructor; auto.
Qed.

Lemma Forall2_mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n l l' :
  (forall a b, R a b -> S b (g a)) -> Forall2 (mrel R n) l l' ->
  Forall2 (mrel S n) l' (map (mpoly_map g) l).
Proof. intros G F. induction F; constructor; auto. apply (mrel_map R); auto. Qed.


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
  c_ball_inb w : (0 <= w)%Z -> forall c, inbE w (c_val c) (c_ball w c) }.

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

(* the initial balls, the right-hand side and the derivative polynomials at precision w *)
Definition ball_y0 {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) w : Bt^(S d) :=
  tuple_map (bt_of w) (start D).
Definition ball_rhs w d (rhs : (PolyExpr C)^(S d)) : (@mpoly Bt (S d))^(S d) :=
  tuple_map (mpoly_map (c_ball w)) (vecp (fun c : C => c) (S d) rhs).
Definition ball_Fis w d (F : (list (@mpoly C (S d)))^(S d)) : (list (@mpoly Bt (S d)))^(S d) :=
  tuple_map (map (mpoly_map (c_ball w))) F.
End Data.

(* The choices of the solver.  None of them matters for correctness.  For solver_reaches
   (reach.v) guard w and w - 2 guard w have to become arbitrarily large with w.
   - guard: at precision w the rounding and the truncation error of a step of size h are
     below h 2^-g; the runs start at precision 20, which grows by the factor 3/2 (solve);
   - order: at precision w the Taylor polynomials have order w / 3 (at most Nmax), because a
     higher order does not help when the rounding error is larger. *)
Definition guard (w : Z) := Z.max 0 (w / 4).
Definition order Nmax w := Nat.min (Nat.max 1 (Z.to_nat (w / 3))) Nmax.

Lemma order_le Nmax w : (order Nmax w <= Nmax)%nat.
Proof. unfold order. lia. Qed.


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
  assert (Rb : forall c x, Rv c x -> inbE w x (c_ball w c))
    by (intros c x E'; apply (inbE_proper w (c_val c)); [symmetry; exact E'|apply c_ball_inb, w0]).
  assert (P : trel (mrel Rv (S d)) (vecp (fun c : C => c) (S d) rhs) pE).
  { intros i Hi a b. unfold pE, vecp.
    rewrite (tuple_map_nth _ _ _ _ (PVar 0)), (tuple_map_nth _ _ _ _ (PVar 0)); auto.
    apply (make_poly_rel Rv R0 R1 Radd Rmul). intros c. unfold Rv. reflexivity. }
  split.
  - intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (0 : @mpoly C (S d))); auto.
    apply (mrel_map Rv); [exact Rb|]. apply P; auto.
  - intros i Hi. unfold ball_Fis, taylor_lists. rewrite (tuple_map_nth _ _ _ _ ([] : list (@mpoly C (S d)))); auto.
    destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ 0), T; auto.
    apply (Forall2_mrel_map Rv (inbE w) (c_ball w) (S d)); [exact Rb|].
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
  rewrite !taylor_lists_nth, !length_map, !taylor_list_length, !skipn_map by exact Hi. f_equal.
  rewrite <- (taylor_list_skipn _ _ n N L). rewrite Nat.sub_diag. cbn [skipn]. f_equal.
Qed.

Lemma run_lists f w p N n ss : (N <= n)%nat -> forall y,
  run w p (ball_Fis w d (taylor_lists f N)) N ss y = run w p (ball_Fis w d (taylor_lists f n)) N ss y.
Proof.
  intros L. induction ss as [|s ss IH]; intros y; [reflexivity|]. cbn [run]. rewrite (step_lists f w p N n s y L).
  destruct step; [apply IH|reflexivity].
Qed.

(* all steps ss at precision w with order N *)
Definition brun w N ss :=
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D N)) N ss (ball_y0 D w).

Lemma brun_run w N ss : (N <= Nmax)%nat ->
  brun w N ss = run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) N ss (ball_y0 D w).
Proof. intros L. unfold brun. rewrite !Fis_at_ok. apply run_lists, L. Qed.

(* a step of size h = 2^-s that also keeps the rounding error (s + g <= w) and the
   truncation error below h 2^-g; it is the step of ballstep.v if it succeeds.  p and F are the
   right-hand side and its derivative polynomials, r the rate and tr the truncation error bound *)
Definition gstep_at (r tr : Q) F w g N s (y : Bt^(S d)) : option (Bt^(S d)) :=
  if (Z.leb (s + g) w && Qle_bool tr (Qmake 1 (Z.to_pos (Z.shiftl 1 (s + g)))))%bool
  then step_at w r tr F N s y else None.
Definition gstep_with (p : (@mpoly Bt (S d))^(S d)) F w g N s (y : Bt^(S d)) : option (Bt^(S d)) :=
  let k := weight_exp w y in let r := radius w k p y in gstep_at r (trunc N k r s) F w g N s y.

Lemma gstep_with_step p F w g N s y : gstep_with p F w g N s y =
  let k := weight_exp w y in
  if (Z.leb (s + g) w && Qle_bool (trunc N k (radius w k p y) s) (Qmake 1 (Z.to_pos (Z.shiftl 1 (s + g)))))%bool
  then step w p F N s y else None.
Proof. reflexivity. Qed.

Definition gstep w g N s y := gstep_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w g N s y.

Fixpoint grun w g N (ss : list Z) (y : Bt^(S d)) : option (Bt^(S d)) :=
  match ss with [] => Some y | s :: ss' =>
    match gstep w g N s y with Some y' => grun w g N ss' y' | None => None end end.

Lemma grun_run w g N ss : forall y r, grun w g N ss y = Some r ->
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) N ss y = Some r.
Proof.
  induction ss as [|s ss IH]; intros y r E; [exact E|]. cbn [grun] in E. cbn [run].
  unfold gstep in E. rewrite gstep_with_step in E. cbv zeta in E.
  destruct andb; [|discriminate].
  destruct step; [apply IH; exact E|discriminate].
Qed.

Lemma grun_snoc w g N ss s y :
  grun w g N (ss ++ [s]) y = match grun w g N ss y with Some y' => gstep w g N s y' | None => None end.
Proof.
  revert y. induction ss as [|s' ss IH]; intros y; cbn [app grun]; [destruct gstep; reflexivity|].
  destruct (gstep w g N s' y); [apply IH|reflexivity].
Qed.

(* the smallest s' >= s, up to s + n, with trunc <= 2^-(s' + g), and trunc for this s' *)
Fixpoint shrink g N k r (s : Z) (n : nat) : Z * Q :=
  let tr := trunc N k r s in
  match n with O => (s, tr) | S n' =>
    if Qle_bool tr (Qmake 1 (Z.to_pos (Z.shiftl 1 (s + g)))) then (s, tr)
    else shrink g N k r (s + 1) n' end.

Lemma shrink_trunc g N k r n : forall s, shrink g N k r s n = (fst (shrink g N k r s n), trunc N k r (fst (shrink g N k r s n))).
Proof. induction n as [|n IH]; intros s; cbn [shrink]; [reflexivity|]. destruct Qle_bool; [reflexivity|apply IH]. Qed.

(* The exponent s of the step size h = 2^-s at the ball a, for guard g at precision w: with
   rho = 2^k and r = 4 M / rho, start from the largest h with h <= rho / (16 M) (4 r <= 1 / h),
   and halve h until the truncation error is at most h 2^-g; step_size_at also returns the
   truncation error bound *)
Definition step_size_at (g w : Z) (k : nat) (r : Q) : Z * Q :=
  shrink g (order Nmax w) k r (Z.log2_up (Qceiling (4 * r)%Q)) (Z.to_nat w).
Definition step_size (p : (@mpoly Bt (S d))^(S d)) (g w : Z) (a : Bt^(S d)) : Z :=
  let k := weight_exp w a in fst (step_size_at g w k (radius w k p a)).

(* The steps at the fixed precision w until time T (the inner loop of the algorithm in the
   paper): l are the steps so far (last step first), each with its exponent s, i.e. size 2^-s,
   and the ball after it; t is the time in units of 2^-w, a the ball at this time, and k the
   number of steps that are left.  The step size h = 2^-s is chosen by step_size;
   the weight exponent e, the rate r = 4 M / rho and the truncation error bound tr are computed
   once for it and the step.  The result
   is true if the steps reach T, and false if there are no steps left or a step fails, for
   example because it is too small for the precision, i.e. not 2^-w <= h 2^-g. *)
Fixpoint steps_with p F (T : Q) (g w : Z) (k : nat) (l : list (Z * Bt^(S d))) (t : Z) (a : Bt^(S d))
  : bool * list (Z * Bt^(S d)) :=
  if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev' l) else
  match k with
  | O => (false, rev' l)
  | S k' =>
    let e := weight_exp w a in
    let r := radius w e p a in
    let '(s, tr) := step_size_at g w e r in
    match gstep_at r tr F w g (order Nmax w) s a with
    | Some a' => steps_with p F T g w k' ((s, a') :: l) (t + Z.shiftl 1 (w - s)) a'
    | None => (false, rev' l) end
  end.

Lemma steps_with_unfold p F T g w k l t a : steps_with p F T g w k l t a =
  if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev l) else
  match k with
  | O => (false, rev l)
  | S k' =>
    let s := step_size p g w a in
    match gstep_with p F w g (order Nmax w) s a with
    | Some a' => steps_with p F T g w k' ((s, a') :: l) (t + Z.shiftl 1 (w - s)) a'
    | None => (false, rev l) end
  end.
Proof.
  destruct k; cbn [steps_with]; unfold rev'; rewrite <- !rev_alt; [reflexivity|].
  unfold step_size, gstep_with, step_size_at. cbv zeta. rewrite shrink_trunc. reflexivity.
Qed.

Definition steps T g w := steps_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) T g w.

Lemma steps_unfold T g w k l t a : steps T g w k l t a =
  if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev l) else
  match k with
  | O => (false, rev l)
  | S k' =>
    let s := step_size (ball_rhs w d ivp.(ivp_rhs)) g w a in
    match gstep w g (order Nmax w) s a with
    | Some a' => steps T g w k' ((s, a') :: l) (t + Z.shiftl 1 (w - s)) a'
    | None => (false, rev l) end
  end.
Proof. apply steps_with_unfold. Qed.

(* the polynomials up to the order at precision w are enough *)
Lemma steps_with_order (D' : ivp_data (E := Ev) ivp Nmax) T g w k : forall l t a,
  steps_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D' (order Nmax w))) T g w k l t a = steps T g w k l t a.
Proof.
  unfold steps. rewrite !Fis_at_ok. induction k as [|k IH]; intros l t a; rewrite !steps_with_unfold; [reflexivity|].
  destruct Qle_bool; [reflexivity|]. cbv zeta. set (s := step_size _ _ _ _).
  rewrite !gstep_with_step, (step_lists _ _ _ _ _ _ _ (order_le Nmax w)).
  destruct (if (_ && _)%bool then _ else _); [apply IH|reflexivity].
Qed.

(* The outer loop: the steps from time 0 at precision w; if they do not reach T, again at 3/2 w.
   D' contains the derivative polynomials computed so far *)
Fixpoint raise_prec (D' : ivp_data (E := Ev) ivp Nmax) (T : Q) (k : nat) (wmax : Z) (n : nat) (w : Z)
  : Z * list (Z * Bt^(S d)) :=
  let N := order Nmax w in
  let D1 := extend D' N in
  let '(b, l) := steps_with (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D1 N)) T (guard w) w k [] 0 (ball_y0 D w) in
  match n with
  | O => (w, l)
  | S n' => if (b || Z.leb wmax w)%bool then (w, l)
            else raise_prec D1 T k wmax n' (Z.min wmax (3 * w / 2))
  end.

Definition time (ss : list Z) : Q :=
  Qred (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q ss 0%Q).

(* the precision and the steps until time T with their balls, with at most k steps and
   precision at most wmax *)
Definition solve T k wmax : Z * list (Z * Bt^(S d)) :=
  raise_prec D T k wmax (Z.to_nat wmax) (Z.max 0 (Z.min 20 wmax)).

(* only the precision and the exponents of the steps *)
Definition choose_steps T k wmax : Z * list Z :=
  let '(w, l) := solve T k wmax in (w, map fst l).

(* the ball after the steps l from the ball y *)
Definition last_ball (y : Bt^(S d)) (l : list (Z * Bt^(S d))) := last (map snd l) y.

Lemma last_ball_snoc y l s a : last_ball y (l ++ [(s, a)]) = a.
Proof. unfold last_ball. rewrite map_app. apply last_last. Qed.

(* the balls of l are those of the run of its steps at precision w *)
Definition is_run w g (l : list (Z * Bt^(S d))) := forall j,
  grun w g (order Nmax w) (map fst (firstn j l)) (ball_y0 D w) = Some (last_ball (ball_y0 D w) (firstn j l)).

Lemma is_run_all w g l : is_run w g l ->
  grun w g (order Nmax w) (map fst l) (ball_y0 D w) = Some (last_ball (ball_y0 D w) l).
Proof. intros R. rewrite <- (firstn_all l). apply R. Qed.

Lemma is_run_snoc w g l s a : is_run w g l ->
  gstep w g (order Nmax w) s (last_ball (ball_y0 D w) l) = Some a -> is_run w g (l ++ [(s, a)]).
Proof.
  intros R G j. destruct (le_lt_dec j (length l)) as [J|J].
  - rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) J), app_nil_r. apply R.
  - rewrite firstn_all2 by (rewrite length_app; cbn [length]; lia).
    rewrite map_app, last_ball_snoc. cbn [map fst]. rewrite grun_snoc, (is_run_all w g l R). exact G.
Qed.

Lemma steps_run T g w : forall k l t a,
  is_run w g (rev l) -> a = last_ball (ball_y0 D w) (rev l) -> is_run w g (snd (steps T g w k l t a)).
Proof.
  induction k as [|k IH]; intros l t a R A; rewrite steps_unfold; destruct Qle_bool; try exact R.
  cbv zeta. set (s := step_size _ _ _ _).
  destruct (gstep w g (order Nmax w) s a) as [a'|] eqn:G; [|exact R].
  rewrite A in G. apply IH; cbn [rev]; [exact (is_run_snoc w g _ s a' R G)|].
  symmetry. apply last_ball_snoc.
Qed.

Lemma raise_prec_run T k wmax : forall n D' w, (0 <= w)%Z ->
  let '(w', l) := raise_prec D' T k wmax n w in (0 <= w')%Z /\ is_run w' (guard w') l.
Proof.
  induction n as [|n IH]; intros D' w W; cbn [raise_prec]; cbv zeta; rewrite steps_with_order;
    pose proof (steps_run T (guard w) w k [] 0 (ball_y0 D w) (fun j => ltac:(rewrite firstn_nil; reflexivity)) eq_refl) as R;
    destruct (steps T (guard w) w k [] 0 (ball_y0 D w)) as [b l]; cbn [snd] in R; [split; auto|].
  destruct (b || Z.leb wmax w)%bool eqn:E; [split; auto|].
  apply orb_false_elim in E. destruct E as [_ E]. apply Z.leb_gt in E.
  apply IH, Z.min_glb; [lia|apply Z.div_pos; lia].
Qed.

(* the balls of solve are those of the run of its steps at its precision *)
Lemma solve_run T k wmax : let '(w, l) := solve T k wmax in (0 <= w)%Z /\ is_run w (guard w) l.
Proof. unfold solve. apply raise_prec_run. lia. Qed.

(* the steps of choose_steps run at its precision *)
Lemma choose_steps_grun T k wmax : let '(w, ss) := choose_steps T k wmax in
  (0 <= w)%Z /\ grun w (guard w) (order Nmax w) ss (ball_y0 D w) <> None.
Proof.
  unfold choose_steps. pose proof (solve_run T k wmax) as R. destruct solve as [w l].
  destruct R as [W R]. split; [exact W|]. rewrite (is_run_all _ _ l R). discriminate.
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
