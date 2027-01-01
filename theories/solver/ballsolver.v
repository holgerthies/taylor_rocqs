(*
   The solver on balls, for coefficients in an exact ring

   The coefficients lie in a ring C, the solution in a complete normed algebra E, and
   the computations use balls of type Bt.

   Definitions:
     CoeffVal, CoeffBall, CoeffsSound == coefficients as elements of E and as balls
     BallApprox, ApproxSound == balls enclosing given elements of E
     BallType C Bt == the solver uses the balls Bt for the coefficients C
     ivp_data ivp == the initial value of the problem ivp in E
     prepare ivp == the data of the problem ivp
     ball_rhs w d rhs == balls for the coefficients of the right-hand side
     ball_coeffs w d rhs N y == balls for the Taylor coefficients at y (taylorcoeffs.v)
     order Nmax w == the order 2 w / 5 of the Taylor polynomials, at most Nmax
     step_size j r == the exponent s of the step size 2^-s = 2^-j h_max
     next_step == the next step and its exponent, if it succeeds
     is_solution D T y == y solves the problem D on [0, T]
     approx_run D T w N j k == at most k steps until T at the precision w, with order N and
         step sizes 2^-j h_max, and whether they reach T
     step_time l k == the time after k steps with the exponents in l
     end_time l, run_time_at l i, run_ball D w l i == the time after all steps of a run l, and
         the time and the balls after i steps
     max_diam w a == the largest diameter of the balls a
     raise_prec == repeats approx_run with a higher precision until T is reached
     solve D T Nmax k wmax == the precision and the steps until T with their balls, for
         orders at most Nmax, at most k steps and precision at most wmax
     attempts wmax w == the number of precisions tried until w
     choose_steps D T Nmax k wmax == only the precision and the exponents of the steps

   Main results:
     encl_D : the balls enclose the data of the problem
     approx_run_is_run, solve_run, choose_steps_run : the results are runs of the steps
         of next_step
*)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean formalsolution mpolynomial polyivp transfer taylorcoeffs normedspace.
Require Import odesolution polyode ball ballstep.
Import ListNotations.

Class CoeffVal (C E : Type) := c_val : C -> E.
Class CoeffBall (C Bt : Type) := c_ball : Z -> C -> positive -> Bt.

Class BallApprox (E Bt : Type) := bt_of : Z -> E -> Bt.

(* the ball type is found from the type of the coefficients *)
Class BallType (C Bt : Type) := {}.

Lemma mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n p q :
  (forall a b, R a b -> S b (g a)) -> mrel R n p q -> mrel S n q (mpoly_map g p).
Proof.
  intros G. revert p q. induction n; simpl; auto.
  intros p q F. induction F; simpl; constructor; auto.
Qed.

Lemma Forall2_equiv_l {X Y} `{Setoid X} (R : X -> Y -> Prop) l l' m : (forall a b c, a == b -> R b c -> R a c) ->
  Forall2 SetoidClass.equiv l l' -> Forall2 R l' m -> Forall2 R l m.
Proof. intros P F. revert m. induction F; intros m G; inversion G; subst; constructor; eauto. Qed.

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

Record ivp_data {C E : Type} {d} (ivp : APIVP (C := C) (d := S d)) := { start : E^(S d) }.
Arguments start {C E d ivp}.

Section Data.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CV : CoeffVal C E} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt} `{BO : BallOps Bt}.
#[local] Existing Instance bt_setoid.

Definition prepare {d} (ivp : APIVP (C := C) (d := S d)) : ivp_data (E := E) ivp :=
  {| start := tuple_map c_val ivp.(ivp_y0) |}.

Definition ball_y0 {d} {ivp : APIVP (C := C) (d := S d)} (D : ivp_data (E := E) ivp) w : Bt^(S d) :=
  tuple_map (bt_of w) (start D).
Definition ball_rhs w d (rhs : (PolyExpr C)^(S d)) : (@mpoly Bt (S d))^(S d) :=
  tuple_map (mpoly_map (fun c => c_ball w c 1)) (vecp (fun c : C => c) (S d) rhs).
Definition ball_coeffs w d (rhs : (PolyExpr C)^(S d)) : nat -> Bt^(S d) -> list (list Bt) :=
  taylor_table (X_rawRing := bt_rawRing w) (fun n => bt_mul w (c_ball w 1 (Pos.of_succ_nat n))) (fun c => c_ball w c 1) rhs.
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

Variables (w : Z) (w0 : (0 <= w)%Z) (d : nat) (rhs : (PolyExpr C)^(S d)).

Definition pE : (@mpoly E (S d))^(S d) := vecp c_val (S d) rhs.

Lemma enclosure_data :
  encl d pE w (ball_rhs w d rhs) (ball_coeffs w d rhs).
Proof.
  destruct value_rel_ops as [R0 [R1 [Radd Rmul]]].
  assert (Rc : forall c, inbE w (c_val c) (c_ball w c 1)).
  { intros c. apply (inbE_proper w (vscale (inject_Q (1 # 1)) (c_val c))); [|apply c_ball_inb, w0].
    transitivity (vscale 1 (c_val c)); [apply vscale_proper; [exact Q1|reflexivity]|apply vscale1]. }
  assert (P : trel (mrel value_rel (S d)) (vecp (fun c : C => c) (S d) rhs) pE).
  { intros i Hi a b. unfold pE, vecp.
    rewrite (tuple_map_nth _ _ _ _ (PVar 0)), (tuple_map_nth _ _ _ _ (PVar 0)); auto.
    apply (make_poly_rel value_rel R0 R1 Radd Rmul). intros c. unfold value_rel. reflexivity. }
  split.
  - intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (0 : @mpoly C (S d))); auto.
    apply (mrel_map value_rel); [|apply P; auto]. intros c x E'. apply (inbE_proper w (c_val c)); [symmetry; exact E'|apply Rc].
  - intros N y y_balls Hy i Hi. unfold pE.
    apply (Forall2_equiv_l (inbE w) _ _ _ (fun a b c Eq => inbE_proper w b a c (symmetry Eq)) (taylor_table_correct c_val (fun n x => vscale (inv_Sn n) x) (fun n x => reflexivity _) rhs N y i Hi)).
    apply (taylor_table_rel (RY := bt_rawRing w) (inbE w)); [apply inbE_zero, w0|apply inbE_one, w0|intros; apply inbE_add; auto|intros; apply inbE_mul; auto| | |exact Hy].
    + intros n x b Hx. apply (inbE_proper w (vscale (inject_Q (1 # Pos.of_succ_nat n)) (c_val 1) * x)); [|apply inbE_mul; [exact w0|apply c_ball_inb, w0|exact Hx]].
      rewrite c_val1, alg_scale_mul, mulC, mul1. reflexivity.
    + exact Rc.
Qed.
End Enclosure.

Definition is_solution `{CR : ConstructiveReals} {E C : Type} `{NormedAlgebra (CR := CR) E}
  `{RawRingWithOpp (A := C)} `{CV : CoeffVal C E} {d} {ivp : APIVP (C := C) (d := S d)}
  (D : ivp_data (E := E) ivp) (T : Q) (y : CRcarrier CR -> E^(S d)) : Type :=
  ivp_solution (poly_field (pE d (ivp_rhs ivp))) (inject_Q 0) (start D) (inject_Q T) y.

Section Runs.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt} `{BO : BallOps Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} (D : ivp_data (E := E) ivp).

Definition const_order (N : nat) (steps : list Z) : list (nat * Z) := map (pair N) steps.

Lemma const_order_snd N steps : map snd (const_order N steps) = steps.
Proof. unfold const_order. rewrite map_map. apply map_id. Qed.

Definition brun w N steps :=
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) (const_order N steps) (ball_y0 D w).

Definition narrow w (y : Bt^(S d)) : bool :=
  forallb (fun i => Qle_bool (bt_diam w (tuple_nth i y (bt_zero w))) 1) (seq 0 (S d)).

Definition next_step (p : (@mpoly Bt (S d))^(S d)) F w N j (y : Bt^(S d)) : option (Z * Bt^(S d)) :=
  if narrow w y then
    let k := weight_exp w y in
    let r := radius w k p y in
    let s := step_size j r in
    match step_at w r (trunc_ulps w N k r s) F N s y with Some y' => Some (s, y') | None => None end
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

Fixpoint srun w N j (steps : list Z) (y : Bt^(S d)) : option (Bt^(S d)) :=
  match steps with [] => Some y | s :: ss' =>
    match next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j y with
    | Some (s', y') => if Z.eqb s' s then srun w N j ss' y' else None
    | None => None end end.

Lemma srun_run w N j steps : forall y r, srun w N j steps y = Some r ->
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) (const_order N steps) y = Some r.
Proof.
  induction steps as [|s steps IH]; intros y r Heq; [exact Heq|]. cbn [srun] in Heq. cbn [const_order map run].
  destruct next_step as [[s' y']|] eqn:St; [|discriminate]. apply next_step_run, proj2 in St.
  destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. rewrite St. apply IH, Heq.
Qed.

Lemma srun_snoc w N j steps s y : srun w N j (steps ++ [s]) y =
  match srun w N j steps y with Some y' => srun w N j [s] y' | None => None end.
Proof.
  revert y. induction steps as [|s' steps IH]; intros y; cbn [app]; [reflexivity|]. cbn [srun].
  destruct next_step as [[s1 y']|]; [|reflexivity]. destruct Z.eqb; [apply IH|reflexivity].
Qed.

(* The steps until T with order N and step sizes 2^-j h_max.  F are the balls for the
   right-hand side, and P computes the Taylor coefficients.  In the loop, l are the steps
   so far, last step first, each with its exponent and the ball after it; t is the time in
   units of 2^-w, a the ball at this time, and k the number of steps that are left *)
Definition approx_run_aux (T : Q) (w : Z) (N : nat) (j : Z)
  : nat -> list (Z * Bt^(S d)) -> Z -> Bt^(S d) -> bool * list (Z * Bt^(S d)) :=
  let F := ball_rhs w d ivp.(ivp_rhs) in
  let P := ball_coeffs w d ivp.(ivp_rhs) in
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

Lemma approx_run_aux_eq T w N j k l t a : approx_run_aux T w N j k l t a =
  if Qle_bool T (t # Z.to_pos (Z.shiftl 1 w)) then (true, rev' l) else
  match k with
  | O => (false, rev' l)
  | S k' =>
    match next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j a with
    | Some (s, a') => approx_run_aux T w N j k' ((s, a') :: l) (t + Z.shiftl 1 (w - s))%Z a'
    | None => (false, rev' l)
    end
  end.
Proof. destruct k; reflexivity. Qed.

Definition approx_run T w N j k : bool * list (Z * Bt^(S d)) :=
  approx_run_aux T w N j k [] 0 (ball_y0 D w).

Definition time (steps : list Z) : Q :=
  Qred (fold_left (fun t s => t + step_length s)%Q steps 0%Q).

Definition step_time (l : list (nat * Z)) (k : nat) : Q := time (firstn k (map snd l)).

Lemma step_time_end l : step_time l (length l) = time (map snd l).
Proof. unfold step_time. rewrite <- (length_map snd l), firstn_all. reflexivity. Qed.

Definition next_prec (wmax w : Z) : Z := Z.min wmax (3 * w / 2).

(* The next attempt has the precision next_prec wmax w, and j + 1 if the order was
   already Nmax. *)
Definition next_j (Nmax : nat) (w j : Z) : Z := if Nat.eqb (order Nmax w) Nmax then (j + 1)%Z else j.

Fixpoint raise_prec (T : Q) (Nmax k : nat) (wmax : Z) (n : nat) (w j : Z)
  : Z * list (Z * Bt^(S d)) :=
  let N := order Nmax w in
  let '(b, l) := approx_run T w N j k in
  match n with
  | O => (w, l)
  | S n' => if (b || Z.leb wmax w)%bool then (w, l)
            else raise_prec T Nmax k wmax n' (next_prec wmax w) (next_j Nmax w j)
  end.

(* the precision of the first attempt: 30 bits, if wmax allows it *)
Definition first_prec (wmax : Z) : Z := Z.max 0 (Z.min 30 wmax).

(* Repeats approx_run, starting with the precision first_prec wmax and j = 0, until T is reached
   or the precision is wmax; raise_prec is this loop. *)
Definition solve T Nmax k wmax : Z * list (Z * Bt^(S d)) :=
  raise_prec T Nmax k wmax (Z.to_nat wmax) (first_prec wmax) 0.

(* the number of attempts of solve, if the last one has the precision w *)
Definition attempts (wmax w : Z) : nat :=
  (fix count n w' := match n with
   | O => 1
   | S n' => if Z.leb w w' then 1 else S (count n' (next_prec wmax w')) end)%nat (Z.to_nat wmax) (first_prec wmax).

Definition choose_steps T Nmax k wmax : Z * list Z :=
  let '(w, l) := solve T Nmax k wmax in (w, map fst l).

Definition last_ball (y : Bt^(S d)) (l : list (Z * Bt^(S d))) := last (map snd l) y.

Definition max_diam w (y : Bt^(S d)) : Q :=
  fold_right Qmax 0%Q (map (fun i => bt_diam w (tuple_nth i y (bt_zero w))) (seq 0 (S d))).

Lemma max_diam_le w y eps : (0 <= eps)%Q ->
  (forall i, (i < S d)%nat -> bt_diam w (tuple_nth i y (bt_zero w)) <= eps)%Q -> (max_diam w y <= eps)%Q.
Proof.
  intros e0 B. unfold max_diam.
  assert (G : forall i, In i (seq 0 (S d)) -> (bt_diam w (tuple_nth i y (bt_zero w)) <= eps)%Q).
  { intros i Hi. apply in_seq in Hi. apply B. lia. }
  induction (seq 0 (S d)) as [|i l IH]; [exact e0|].
  apply Q.max_lub; [apply G; left; reflexivity|].
  apply IH. intros j Hj. apply G. right. exact Hj.
Qed.

Definition end_time (l : list (Z * Bt^(S d))) : Q := time (map fst l).
Definition run_time_at (l : list (Z * Bt^(S d))) i : Q := end_time (firstn i l).
Definition run_ball w (l : list (Z * Bt^(S d))) i : Bt^(S d) := last_ball (ball_y0 D w) (firstn i l).

Lemma last_ball_snoc y l s a : last_ball y (l ++ [(s, a)]) = a.
Proof. unfold last_ball. rewrite map_app. apply last_last. Qed.

Definition is_run w N j (l : list (Z * Bt^(S d))) := forall i,
  srun w N j (map fst (firstn i l)) (ball_y0 D w) = Some (run_ball w l i).

Lemma is_run_all w N j l : is_run w N j l ->
  srun w N j (map fst l) (ball_y0 D w) = Some (last_ball (ball_y0 D w) l).
Proof.
  intros R. specialize (R (length l)).
  unfold run_ball in R. rewrite firstn_all in R. exact R.
Qed.

Lemma is_run_snoc w N j l s a : is_run w N j l ->
  srun w N j [s] (last_ball (ball_y0 D w) l) = Some a -> is_run w N j (l ++ [(s, a)]).
Proof.
  intros R G i. unfold run_ball. destruct (le_lt_dec i (length l)) as [J|J].
  - rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) J), app_nil_r. apply R.
  - rewrite firstn_all2 by (rewrite length_app; cbn [length]; lia).
    rewrite map_app, last_ball_snoc. cbn [map fst]. rewrite srun_snoc, (is_run_all w N j l R). exact G.
Qed.

Lemma approx_run_aux_is_run T w N j : forall k l t a,
  is_run w N j (rev l) -> a = last_ball (ball_y0 D w) (rev l) -> is_run w N j (snd (approx_run_aux T w N j k l t a)).
Proof.
  induction k as [|k IH]; intros l t a R A; rewrite approx_run_aux_eq; unfold rev'; rewrite <- !rev_alt;
    destruct Qle_bool; try exact R.
  destruct next_step as [[s a']|] eqn:G; [|exact R]. rewrite A in G.
  apply IH; cbn [rev]; [|symmetry; apply last_ball_snoc].
  apply is_run_snoc; [exact R|]. cbn [srun]. rewrite G, Z.eqb_refl. reflexivity.
Qed.

Lemma approx_run_is_run T w N j k : is_run w N j (snd (approx_run T w N j k)).
Proof.
  apply approx_run_aux_is_run; [|reflexivity].
  intros i. unfold run_ball. cbn [rev]. rewrite firstn_nil. reflexivity.
Qed.

Lemma raise_prec_run T Nmax k wmax : forall n w j, (0 <= w)%Z ->
  let '(w', l) := raise_prec T Nmax k wmax n w j in (0 <= w')%Z /\ exists j', is_run w' (order Nmax w') j' l.
Proof.
  induction n as [|n IH]; intros w j W; cbn [raise_prec]; cbv zeta;
    pose proof (approx_run_is_run T w (order Nmax w) j k) as R;
    destruct (approx_run T w _ _ k) as [b l]; cbn [snd] in R; [split; eauto|].
  destruct (b || Z.leb wmax w)%bool eqn:Heq; [split; eauto|].
  apply orb_false_elim in Heq. destruct Heq as [_ Heq]. apply Z.leb_gt in Heq.
  apply IH. unfold next_prec. apply Z.min_glb; [lia|apply Z.div_pos; lia].
Qed.

Lemma solve_run T Nmax k wmax : let '(w, l) := solve T Nmax k wmax in (0 <= w)%Z /\ exists j, is_run w (order Nmax w) j l.
Proof. unfold solve. apply raise_prec_run. unfold first_prec. lia. Qed.

Lemma choose_steps_run T Nmax k wmax : let '(w, steps) := choose_steps T Nmax k wmax in
  (0 <= w)%Z /\ exists j, srun w (order Nmax w) j steps (ball_y0 D w) <> None.
Proof.
  unfold choose_steps. pose proof (solve_run T Nmax k wmax) as R. destruct solve as [w l].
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
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} (D : ivp_data (E := E) ivp).

Lemma encl_D w (w0 : (0 <= w)%Z) :
  encl (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) w (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)).
Proof. apply enclosure_data; auto. Qed.

Lemma y0_inb w (w0 : (0 <= w)%Z) : start D ∈[w] ball_y0 D w.
Proof.
  intros i Hi a b. unfold ball_y0.
  rewrite (tuple_map_nth _ _ _ _ a) by auto. apply bt_of_inb, w0.
Qed.

End EnclosureData.
