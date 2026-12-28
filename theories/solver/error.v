(*
   The errors of a run of the solver on balls

   The diameters after one step are bounded in stepbounds.v. The diameters of a whole run are
   then bounded by a discrete version of Gronwall's inequality.

   Definitions:
     ApproxRounded == the diameter of the ball that approximates a point is bounded
     diam_bound eta n t == the bound 2 eta (1 + t)^n - eta for the diameters after time t,
         where the errors of a step of size h are at most eta h
     error_invariant == the diameters after the steps of a run satisfy this bound

   Main results:
     step_size_le : the step sizes are bounded from below
     step_errors : the truncation and rounding errors of a step of size h are at most eta h
     step_diam : step_bound for a step of a run
     gronwall_step : such steps preserve the bound diam_bound
     error_invariant_run : so it holds for the diameters of every run up to time T
     params_large : for enough precision and small enough steps, every run before T can be
         extended by a step, and its balls have diameter at most eps
*)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean powers formalsolution polynomial mpolynomial polyivp transfer normedspace.
Require Import derivative odesolution polyode polystep ball ballreals rounding ballstep ballsolver real_solver.
Require Import correctness stepbounds.
Local Open Scope Q_scope.
Local Infix "<=" := (CRle _) : algebra_scope.

(** * Bounds for the centers through the solution *)
Lemma time_nonneg ss : 0 <= time ss.
Proof.
  unfold time. rewrite Qred_correct.
  assert (G : forall l q, 0 <= q -> 0 <= fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s))) l q).
  { induction l as [|x l IH]; intros q Q0; simpl; auto. apply IH.
    assert (0 <= 1 # Z.to_pos (Z.shiftl 1 x)) by (unfold QArith_base.Qle; simpl; lia). lra. }
  apply G. lra.
Qed.

Section ApproxRounded.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{BA : !BallApprox E Bt}.

Class ApproxRounded := approx_diam w x q : (0 <= w)%Z -> (`|x| <= inject_Q q)%alg ->
  bt_diam w (bt_of w x) <= bt_loss (E := E) (Bt := Bt) * (1 + q) * ulp w.
End ApproxRounded.

#[global] Instance real_approx_rounded : ApproxRounded (CR := BRealConstructive) (E := BR) (Bt := ball).
Proof.
  intros w x q w0 Hq. pose proof (bound_nonneg _ _ Hq). cbn [bt_diam real_ball_ops bt_loss real_rounding]. rewrite size_ulp.
  pose proof (bs_e x (Z.to_N w)). apply Qmult_le_compat_r; [|discriminate]. apply (Qle_trans _ (inject_Z 8)); [|change (inject_Z 8) with 8; lra].
  rewrite <- Zle_Qle. cbv [bt_of real_approx]. lia.
Qed.

Section EndPoints.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{BA : !BallApprox E Bt}
  `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

Lemma end_bounded (Y : CRcarrier CR -> @tuple (S d) E) (T B : Q) w N pre yb : (0 <= w)%Z ->
  ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  (forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat -> CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B)) ->
  time pre <= T -> brun D w N pre = Some yb ->
  forall i, (i < S d)%nat -> let b := tuple_nth i yb (bt_zero w) in
  bounded_by (CR := CR) (E := E) w b (B + bt_diam w b) (bt_diam w b).
Proof.
  intros w0 [Y0 DY] HB HT E' i Hi b. unfold brun in E'.
  assert (Yb : inbE w (tuple_nth i (Y (inject_Q (time pre))) zero) (tuple_nth i yb (bt_zero w))).
  { destruct pre as [|s pre'].
    - cbn [run] in E'. injection E' as <-. change (time nil) with 0%Q.
      refine (inbE_proper w _ _ _ _ (y0_inb D w w0 i Hi zero (bt_zero w))).
      apply tuple_nth_proper; [symmetry; exact Y0|reflexivity].
    - assert (Hr : run w (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) (const_order N (s :: pre')) (ball_y0 D w) <> None)
        by (rewrite E'; discriminate).
      destruct (ball_run_correct (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) w _ _ (const_order N (s :: pre')) (start D) (ball_y0 D w)
                  w0 (encl_D w w0) ltac:(simpl; lia) (y0_inb D w w0) Hr) as [Y' [[_ Sb] U]].
      specialize (Sb _ yb (le_n _)). rewrite firstn_all in Sb. specialize (Sb E' i Hi zero (bt_zero w)).
      rewrite const_order_snd in *. rename Sb into X.
      rewrite firstn_all2 in X by (unfold const_order; rewrite length_map; apply le_n).
      assert (L : CRle CR (inject_Q (time (s :: pre'))) (inject_Q T)) by (apply Qle; exact HT).
      assert (I : in_interval (inject_Q 0) (inject_Q (time (s :: pre'))) (inject_Q (time (s :: pre')) : CRcarrier CR))
        by (split; [apply Qle, time_nonneg|apply le_refl]).
      pose proof (U Y (pair Y0 (solution_restrict _ _ _ _ _ _ (le_refl _) L DY)) _ I) as UY.
      refine (inbE_proper w _ _ _ _ X). apply tuple_nth_proper; [symmetry; exact UY|reflexivity]. }
  assert (I : in_interval (inject_Q 0) (inject_Q T) (inject_Q (time pre) : CRcarrier CR)) by (split; apply Qle; [apply time_nonneg|exact HT]).
  specialize (HB _ I i ltac:(lia)).
  fold b in Yb. pose proof (bound_nonneg _ _ HB). pose proof (bound_nonneg _ _ (inbE_diam w _ _ b w0 Yb Yb)).
  split; [lra|]. split; [|split; [auto|apply Qle_refl]]. intros x Hx.
  rewrite Qplus, addC. rewrite (vadd_vsub x (tuple_nth i (Y (inject_Q (time pre))) zero)).
  apply (le_trans _ _ _ (norm_triangle _ _)). exact (le_le_plus_le _ _ _ _ (inbE_diam w _ _ b w0 Hx Yb) HB).
Qed.
End EndPoints.

Lemma time_snoc pre s : Qeq (time (pre ++ cons s nil)) (time pre + (1 # Z.to_pos (Z.shiftl 1 s))).
Proof. unfold time. rewrite !Qred_correct, fold_left_app. reflexivity. Qed.

Local Notation e2 k := (inject_Z (Z.shiftl 1 k)).

(** * A discrete version of Gronwall's inequality *)
(* If d' <= (1 + a h) d + eta h in every step of size h and d <= eta at the start, then d is
   at most 2 eta (1 + t)^n after time t <= T, where n >= (a + 1) (T + 1). *)
Section Gronwall.
Variables (a eta T : Q) (n : nat).
Hypotheses (a0 : 0 <= a) (eta0 : 0 <= eta) (Hn : (a + 1) * (T + 1) <= inject_Z (Z.of_nat n)).

Definition diam_bound t := 2 * eta * qpow (1 + t) n - eta.

Lemma qpow_ge1 t : 0 <= t -> 1 <= qpow (1 + t) n.
Proof. intros t0. rewrite <- (qpow_one n) at 1. apply qpow_mono; lra. Qed.

Lemma diam_bound_ge t : 0 <= t -> eta <= diam_bound t.
Proof. intros t0. unfold diam_bound. pose proof (Qmult_le_l' _ _ _ eta0 (qpow_ge1 t t0)). lra. Qed.

Lemma growth t h : 0 <= t <= T -> 0 <= h -> (1 + (a + 1) * h) * qpow (1 + t) n <= qpow (1 + t + h) n.
Proof.
  intros [t0 tT] h0. set (x := h / (1 + t)).
  assert (Ex : Qeq (x * (1 + t)) h) by (unfold x; field; lra).
  assert (x0 : 0 <= x) by (apply Qle_shift_div_l; lra).
  assert (E : Qeq (1 + t + h) ((1 + t) * (1 + x))) by (rewrite <- Ex at 1; ring).
  rewrite (qpow_eq _ _ n E), qpow_mul, Qmult_comm. apply Qmult_le_l'; [apply qpow_nonneg; lra|].
  apply (Qle_trans _ (1 + inject_Z (Z.of_nat n) * x)); [|apply bernoulli, x0].
  assert ((a + 1) * (1 + t) <= inject_Z (Z.of_nat n)) by (apply (Qle_trans _ ((a + 1) * (T + 1))); [apply Qmult_le_l'; lra|exact Hn]).
  assert ((a + 1) * (1 + t) * x <= inject_Z (Z.of_nat n) * x) by (apply Qmult_le_compat_r; assumption).
  assert (Qeq ((a + 1) * h) ((a + 1) * (1 + t) * x)) by (rewrite <- Ex at 1; ring). lra.
Qed.

Lemma gronwall_step t h t' d d' : 0 <= t <= T -> 0 <= h -> Qeq t' (t + h) ->
  d <= diam_bound t -> d' <= (1 + a * h) * d + eta * h -> d' <= diam_bound t'.
Proof.
  intros t0 h0 Et Hd Hd'. pose proof (growth t h t0 h0) as Gr. pose proof (qpow_ge1 t (proj1 t0)) as Q1'.
  assert (E : Qeq (1 + t + h) (1 + t')) by (rewrite Et; ring). rewrite (qpow_eq _ _ n E) in Gr.
  assert (x0 : 0 <= a * h) by (apply Qmult_le_0_compat; assumption).
  assert (X := Qmult_le_l' _ _ (1 + a * h) ltac:(lra) Hd). unfold diam_bound in *.
  set (q := qpow (1 + t) n) in *. set (q' := qpow (1 + t') n) in *.
  pose proof (Qmult_le_l' _ _ _ eta0 Gr) as X1.
  pose proof (Qmult_le_0_compat _ _ eta0 h0) as eh. pose proof (Qmult_le_l' _ _ _ eh Q1') as X2.
  pose proof (Qmult_le_0_compat _ _ eta0 x0) as X3. lra.
Qed.
End Gronwall.

#[local] Opaque growth_const rounding_const.

Section Errors.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := Ev) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)}.
#[local] Existing Instance bt_setoid.
Local Notation bounded := (bounded (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation real_bounded := (rounding.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation diam := (bt_diam (Bt := Bt)).
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).
Hypothesis HN : (1 <= Nmax)%nat.
Variables (Y : CRcarrier CR -> @tuple (S d) Ev) (T B : Q).
Hypothesis HY : ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y.
Hypothesis HB : forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
  CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).

Let L := 8 + Qabs (bt_loss (CR := CR) (E := Ev) (Bt := Bt)).
Let M := Qabs B + 1.
Let I0 := L * (1 + Qabs B).
Let Rm := radius_max (ivp_rhs ivp) L M.
Let a := fold_right Qmax 0 (map (fun N => growth_const (ivp_rhs ivp) L N M) (seq 0 (S Nmax))).
Let round N := rounding_const (ivp_rhs ivp) L N M.
Let c := fold_right Qmax 0 (map round (seq 0 (S Nmax))).
Let G := qpow 2 (kmax L M).
Let K := 4 * (G * Rm) + c.
Let n := Z.to_nat (Qceiling ((a + 1) * (Qabs T + 1))).
Let C0 := K + I0.
Let Lx := Z.log2_up (Qceiling (4 * Rm)).

Lemma L8 : 8 <= L.
Proof. unfold L. pose proof (Qabs_nonneg (bt_loss (CR := CR) (E := Ev) (Bt := Bt))). lra. Qed.

Lemma HL : Qabs (bt_loss (CR := CR) (E := Ev) (Bt := Bt)) <= L.
Proof. unfold L. lra. Qed.

Lemma I0_nonneg : 0 <= I0.
Proof. apply Qmult_le_0_compat; [pose proof L8|pose proof (Qabs_nonneg B)]; lra. Qed.

Lemma Rm_nonneg : 0 <= Rm.
Proof.
  assert (M1 : 1 <= M) by (unfold M; pose proof (Qabs_nonneg B); lra).
  set (w := Z.log2_up (Qceiling L)). assert (w0 : (0 <= w)%Z) by apply Z.log2_up_nonneg.
  assert (Lw : L * ulp w <= 1).
  { rewrite <- (ulp_p w w0), (Qmult_comm (ulp w)). apply Qmult_le_compat_r; [|discriminate].
    apply (Qle_trans _ _ _ (Qle_ceiling L)). rewrite <- Zle_Qle, Z.shiftl_1_l.
    destruct (Z.le_gt_cases (Qceiling L) 1); [pose proof (Z.pow_pos_nonneg 2 w); lia|apply Z.log2_up_spec; lia]. }
  assert (Hz : forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i (cvec (S d) (bt_zero w)) (bt_zero w)) M 1).
  { intros i Hi. rewrite cvec_nth by auto. 
    apply (bounded_by_weaken _ _ _ _ _ _ (proj2 (bE_zero L HL w w0 1 ltac:(lra)))); cbn [mc mr mu cst maj_round]; lra. }
  destruct (radius_bounded (ivp_rhs ivp) L L8 HL w w0 (cvec (S d) (bt_zero w)) M 1 ltac:(lra) Hz). unfold Rm. lra.
Qed.

Lemma G_nonneg : 0 <= G.
Proof. unfold G. rewrite qpow2. change 0 with (inject_Z 0). rewrite <- Zle_Qle. apply Z.pow_nonneg. lia. Qed.

Lemma Lx_nonneg : (0 <= Lx)%Z.
Proof. apply Z.log2_up_nonneg. Qed.

Lemma a_nonneg : 0 <= a.
Proof. apply (fold_max_nonneg (fun N => growth_const (ivp_rhs ivp) L N M)). Qed.

Lemma n_a : (a + 1) * (Qabs T + 1) <= inject_Z (Z.of_nat n).
Proof. unfold n. apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. Qed.

Lemma round_le N : (N <= Nmax)%nat -> round N <= c.
Proof. intros HN'. apply (fold_max_ge round), in_seq0. lia. Qed.

Lemma c_ge2 : 2 <= c.
Proof. pose proof (round_le 0 (Nat.le_0_l _)). pose proof (rounding_const_ge4 (ivp_rhs ivp) L 0 M). unfold round in *. lra. Qed.

Lemma K_nonneg : 0 <= K.
Proof. unfold K. pose proof c_ge2. pose proof (Qmult_le_0_compat _ _ G_nonneg Rm_nonneg). lra. Qed.

(** * Induction on the steps *)
(* g is the number of bits of the error bound: the truncation error of a step is at most
   8 M h 2^-g (guard), and h 2^-g >= 2^-w (room). *)
Section Large.
Variables (w g : Z) (N : nat) (j : Z).
Hypothesis g0 : (0 <= g)%Z.
Hypothesis j0 : (0 <= j)%Z.
Hypothesis N1 : (1 <= N)%nat.
Hypothesis NN : (N <= Nmax)%nat.
Hypothesis guard : (g <= (j + 2) * Z.of_nat N)%Z.
Hypothesis room : (Lx + j + g <= w)%Z.
Hypothesis Gb : 2 * (C0 * qpow (2 + Qabs T) n) <= 1 * e2 g.

Lemma gw : (g <= w)%Z. Proof. pose proof Lx_nonneg. lia. Qed.

Lemma w_nonneg : (0 <= w)%Z. Proof. pose proof gw. lia. Qed.

(* the errors of a step of size h are at most eta h, and the diameters after time t at most
   diam_bound t *)
Let eta := C0 * ulp g.
Local Notation diam_bound := (diam_bound eta n).
Definition error_invariant ss (y : @tuple (S d) Bt) :=
  forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= diam_bound (time ss).

Lemma C0_nonneg : 0 <= K /\ 0 <= I0 /\ 0 <= C0.
Proof. pose proof K_nonneg. pose proof I0_nonneg. unfold C0. lra. Qed.

Lemma eta_nonneg : 0 <= eta.
Proof. apply Qmult_le_0_compat; [apply C0_nonneg|discriminate]. Qed.

Lemma diam_bound_small t eps : 0 <= t -> t <= Qabs T + 1 -> 2 * (C0 * qpow (2 + Qabs T) n) <= eps * e2 g -> diam_bound t <= eps.
Proof.
  intros t0 tT He. pose proof eta_nonneg. pose proof (ulp_p g g0) as Up.
  assert (eta * qpow (1 + t) n <= eta * qpow (2 + Qabs T) n) by (apply Qmult_le_l'; [assumption|apply qpow_mono; lra]).
  pose proof (Qmult_le_compat_r _ _ (ulp g) He ltac:(discriminate)) as X.
  assert (Qeq (eps * e2 g * ulp g) eps) by (transitivity (eps * (ulp g * e2 g)); [ring|rewrite Up; ring]).
  assert (Qeq (2 * (C0 * qpow (2 + Qabs T) n) * ulp g) (2 * (eta * qpow (2 + Qabs T) n))) by (unfold eta; ring).
  unfold diam_bound. lra.
Qed.

Lemma error_invariant_bounded ss y : srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T -> error_invariant ss y ->
  0 <= diam_bound (time ss) <= 1 /\
  forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M (diam_bound (time ss)).
Proof.
  intros E Tl Hb. pose proof (time_nonneg ss) as t0. pose proof (Qle_Qabs T).
  pose proof eta_nonneg. pose proof (diam_bound_ge eta n eta_nonneg _ t0).
  assert (r1 : diam_bound (time ss) <= 1) by (apply diam_bound_small; [exact t0|lra|exact Gb]).
  split; [split; [lra|exact r1]|]. intros i Hi.
  assert (E' : brun D w N ss = Some y) by exact (srun_run w N j ss _ _ E).
  pose proof (end_bounded D Y T B w N ss y w_nonneg HY HB Tl E' i Hi) as Hy. cbv zeta in Hy.
  specialize (Hb i Hi). set (b := tuple_nth i y (bt_zero w)) in *.
  pose proof (Qle_Qabs B). 
  apply (bounded_by_weaken _ _ _ _ _ _ Hy); unfold M; lra.
Qed.

(** ** A single step *)
(* the points of the balls y have norm at most M, and their diameters are at most r *)
Local Notation balls_bounded y r := (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M r).
Local Notation rate y := (radius w (weight_exp w y) (ball_rhs w d (ivp_rhs ivp)) y).
Local Notation trunc y s := (trunc_error N (weight_exp w y) (rate y) s).
Local Notation len s := (1 # Z.to_pos (Z.shiftl 1 s)).

(* the step sizes are at least 2^-(Lx + j) *)
Lemma step_size_le y r : 0 <= r <= 1 -> balls_bounded y r -> (step_size j (rate y) <= Lx + j)%Z.
Proof.
  intros r01 Hy. destruct (radius_bounded (ivp_rhs ivp) L L8 HL w w_nonneg y M r r01 Hy) as [_ RR].
  fold Rm in RR. unfold step_size.
  assert (Z.log2_up (Qceiling (4 * rate y)) <= Lx)%Z by (apply Z.log2_up_le_mono, Qceiling_resp_le; lra). lia.
Qed.

(* the truncation and rounding errors of a step *)
Lemma step_errors y s r : 0 <= r <= 1 -> balls_bounded y r -> s = step_size j (rate y) ->
  0 <= trunc y s /\ 2 * trunc y s + c * ulp w <= eta * len s.
Proof.
  intros Hr Hy Es. pose proof (step_size_le y r Hr Hy) as Sw. rewrite <- Es in Sw.
  destruct (radius_bounded (ivp_rhs ivp) L L8 HL w w_nonneg y M r Hr Hy) as [R0 RR]. fold Rm in RR.
  pose proof (weight_le L L8 HL w w_nonneg y M r Hr Hy) as Kk.
  destruct (step_size_spec N (weight_exp w y) _ g _ s g0 j0 guard (radius_ge1 w _ _ y w_nonneg) Es) as [s0 [_ Ctr]].
  pose proof (h_e2 s s0) as hs. pose proof c_ge2 as c2. pose proof I0_nonneg as i0.
  set (tr := trunc y s) in *. set (h := len s) in *. assert (h0 : 0 < h) by reflexivity.
  assert (tr0 : 0 <= tr) by (apply Qmult_le_0_compat; [apply qpow_nonneg; discriminate|]; apply Qmult_le_0_compat; [discriminate|];
    apply qpow_nonneg, Qmult_le_0_compat; [exact R0|discriminate]).
  split; [exact tr0|].
  assert (Gk : 0 <= qpow 2 (weight_exp w y) <= G).
  { unfold G. rewrite !qpow2. change 0 with (inject_Z 0). rewrite <- !Zle_Qle.
    split; [apply Z.pow_nonneg; lia|apply Z.pow_le_mono_r; lia]. }
  assert (T1 : tr * e2 (s + g) <= 2 * (G * Rm)).
  { apply (Qle_trans _ _ _ Ctr). apply Qmult_le_l'; [discriminate|]. apply Qmult_le_compat_nonneg; split; lra. }
  assert (T2 : c * ulp w * e2 (s + g) <= c).
  { assert (e2 (s + g) <= e2 w) by (apply e2_mono; pose proof g0; lia).
    assert (X : c * ulp w * e2 (s + g) <= c * ulp w * e2 w) by (apply Qmult_le_l'; [apply Qmult_le_0_compat; [lra|discriminate]|assumption]).
    rewrite <- (Qmult_assoc c (ulp w) (e2 w)), (ulp_p w w_nonneg) in X. lra. }
  apply (Qmult_le_r _ _ (e2 (s + g))); [apply e2_pos; pose proof g0; lia|].
  assert (E : Qeq (eta * h * e2 (s + g)) C0).
  { rewrite shiftl_add by (exact s0 || exact g0). pose proof (ulp_p g g0) as Up.
    transitivity (C0 * (ulp g * e2 g) * (h * e2 s)); [unfold eta; ring|rewrite Up, hs; ring]. }
  rewrite E. unfold C0, K. lra.
Qed.

(* the diameters after a step *)
Lemma step_diam y y' s r : 0 <= r <= 1 -> balls_bounded y r ->
  next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j y = Some (s, y') ->
  forall i, (i < S d)%nat -> diam w (tuple_nth i y' (bt_zero w)) <= (1 + a * len s) * r + (2 * trunc y s + c * ulp w).
Proof.
  intros Hr Hy St i Hi. apply next_step_run in St as [Es St].
  pose proof (step_bound (ivp_rhs ivp) L L8 HL w w_nonneg N y y' M r s
                Hr Hy St i Hi) as Bd.
  pose proof (Qmult_le_compat_r _ _ (ulp w) (round_le N NN) ltac:(discriminate)).
  assert (Aa : growth_const (ivp_rhs ivp) L N M <= a) by (apply (fold_max_ge (fun N => growth_const (ivp_rhs ivp) L N M)), in_seq0; lia).
  pose proof (Qmult_le_l' _ _ _ (proj1 Hr) (Qmult_le_compat_r _ _ (len s) Aa ltac:(discriminate))).
  unfold round in *. set (h := len s) in *. lra.
Qed.

Lemma narrow_ok y : (forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= 1) -> narrow (d := d) w y = true.
Proof. intros Hy. apply forallb_forall. intros i Hi. apply in_seq in Hi. apply Qle_bool_iff, Hy. lia. Qed.

(** ** Induction *)
Lemma error_invariant_step ss s y y' : srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  error_invariant ss y -> srun (ivp := ivp) w N j (cons s nil) y = Some y' -> error_invariant (ss ++ cons s nil) y'.
Proof.
  intros E Tl Hb Gs i Hi. destruct (error_invariant_bounded ss y E Tl Hb) as [r01 Hy].
  cbn [srun] in Gs. destruct next_step as [[s' y1]|] eqn:St; [|discriminate].
  destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. injection Gs as ->.
  destruct (step_errors y s _ r01 Hy (proj1 (next_step_run _ _ _ _ _ _ _ _ St))) as [_ De].
  pose proof (step_diam y y' s _ r01 Hy St i Hi). pose proof (Qle_Qabs T).
  apply (gronwall_step a eta (Qabs T) n a_nonneg eta_nonneg n_a (time ss) (len s) _ (diam_bound (time ss)));
    [split; [apply time_nonneg|lra]|discriminate|apply time_snoc|apply Qle_refl|lra].
Qed.

Lemma error_invariant_run ss : forall y, srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T -> error_invariant ss y.
Proof.
  induction ss as [|s ss IH] using rev_ind; intros y E Tl.
  - injection E as <-. pose proof (e2_pos w w_nonneg) as Ew. pose proof I0_nonneg as i0.
    intros i Hi. unfold ball_y0. rewrite (tuple_map_nth _ _ _ _ (tuple_nth i (start D) zero)) by auto.
    apply (Qle_trans _ (I0 * ulp w)).
    { change (time nil) with 0 in Tl.
      assert (In : in_interval (inject_Q 0) (inject_Q T) (inject_Q 0 : CRcarrier CR)) by (split; [apply le_refl|apply Qle; exact Tl]).
      pose proof (HB _ In i ltac:(lia)) as Bi.
      assert (Sb : CRle CR (norm (tuple_nth i (start D) zero)) (inject_Q (Qabs B))).
      { apply (le_trans _ (norm (tuple_nth i (Y (inject_Q 0)) zero))).
        - assert (E0 : SetoidClass.equiv (tuple_nth i (start D) zero) (tuple_nth i (Y (inject_Q 0)) zero)) by (apply tuple_nth_proper; [symmetry; exact (fst HY)|reflexivity]).
          rewrite E0. apply le_refl.
        - apply (le_trans _ _ _ Bi). apply Qle, Qle_Qabs. }
      rewrite (tuple_nth_indep (start D) i _ zero) by auto.
      apply (Qle_trans _ _ _ (approx_diam w _ _ w_nonneg Sb)). pose proof (Qabs_nonneg B).
      apply Qmult_le_compat_r; [|discriminate]. unfold I0. apply Qmult_le_compat_r; [|lra].
      pose proof (Qle_Qabs (bt_loss (CR := CR) (E := Ev) (Bt := Bt))). unfold L. lra. }
    apply (Qle_trans _ eta); [|apply (diam_bound_ge eta n eta_nonneg); discriminate].
    assert (Ug : ulp w <= ulp g).
    { apply inv_le; [exact g0|]. rewrite <- (ulp_p w w_nonneg). apply Qmult_le_l'; [discriminate|].
      apply e2_mono; pose proof g0; pose proof gw; lia. }
    pose proof K_nonneg. unfold eta, C0. apply Qmult_le_compat_nonneg; split; try lra. discriminate.
  - rewrite srun_snoc in E. destruct (srun (ivp := ivp) w N j ss (ball_y0 D w)) as [y1|] eqn:E1; [|discriminate].
    assert (Tl0 : time ss <= T).
    { rewrite time_snoc in Tl. assert (0 < 1 # Z.to_pos (Z.shiftl 1 s)) by reflexivity. lra. }
    exact (error_invariant_step ss s y1 y E1 Tl0 (IH y1 eq_refl Tl0) E).
Qed.

(* the last step may go beyond T *)
Lemma diam_small ss y eps : srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> 0 <= T -> time (removelast ss) <= T ->
  2 * (C0 * qpow (2 + Qabs T) n) <= eps * e2 g ->
  forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= eps.
Proof.
  intros E T0 Tl He i Hi. pose proof (Qle_Qabs T) as TT.
  assert (X : error_invariant ss y /\ time ss <= Qabs T + 1).
  { destruct ss as [|s ss _] using rev_ind.
    - split; [apply error_invariant_run; [exact E|exact T0]|]. change (time nil) with 0. lra.
    - rewrite removelast_last in Tl. rewrite srun_snoc in E.
      destruct (srun (ivp := ivp) w N j ss (ball_y0 D w)) as [y1|] eqn:E1; [|discriminate].
      split; [exact (error_invariant_step ss s y1 y E1 Tl (error_invariant_run ss y1 E1 Tl) E)|].
      cbn [srun] in E. destruct next_step as [[s' y']|] eqn:St; [|discriminate].
      destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. apply next_step_run, proj2, step_exp_range in St.
      rewrite time_snoc. assert (1 # Z.to_pos (Z.shiftl 1 s) <= 1) by (unfold QArith_base.Qle; cbn [Qnum Qden]; lia). lra. }
  destruct X as [X Ts]. exact (Qle_trans _ _ _ (X i Hi) (diam_bound_small _ eps (time_nonneg ss) Ts He)).
Qed.

Lemma step_choice ss y : srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j y = Some (s, y').
Proof.
  intros E Tl. set (r := radius w (weight_exp w y) (ball_rhs w d (ivp_rhs ivp)) y).
  pose proof (error_invariant_run ss y E Tl) as Hd.
  destruct (error_invariant_bounded ss y E Tl Hd) as [[rho0 r1] Hy]. unfold error_invariant in Hd.
  set (rho := diam_bound (time ss)) in *.
  rewrite next_step_ok, (narrow_ok y (fun i Hi => Qle_trans _ _ _ (Hd i Hi) r1)). cbv zeta. fold r.
  pose proof (step_size_le y rho (conj rho0 r1) Hy) as Sw. fold r in Sw. pose proof g0 as gn. pose proof w_nonneg as wn. set (s := step_size j r) in *.
  destruct (step_exp r) as [L0 L1].
  assert (Ls : (Z.log2_up (Qceiling (4 * r)) <= s)%Z) by (pose proof j0; unfold s, step_size; lia).
  set (Lr := Z.log2_up (Qceiling (4 * r))) in *. assert (s0 : (0 <= s)%Z) by lia.
  assert (q4 : r * (1 # Z.to_pos (Z.shiftl 1 s)) <= 1 # 4).
  { assert (e2 Lr <= e2 s) by (apply e2_mono; lia).
    apply (Qmult_le_r _ _ (e2 s) (e2_pos s s0)). rewrite <- Qmult_assoc, h_e2 by exact s0. lra. }
  unfold step, step_at. cbv zeta. fold r.
  assert (C' : (Qle_bool (r * (1 # Z.to_pos (Z.shiftl 1 s))) (1 # 4) && Z.leb 0 s && Z.leb s w)%bool = true).
  { rewrite !andb_true_iff, !Z.leb_le, Qle_bool_iff. repeat split; [exact q4|lia|lia]. }
  rewrite C'. eexists _, _. reflexivity.
Qed.
End Large.

Lemma params_large eps : 0 < eps -> exists c0, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c0 <= (j + 2) * Z.of_nat N)%Z -> (c0 + j <= w)%Z ->
  (0 <= w)%Z /\
  (forall ss y, srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
    exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j y = Some (s, y')) /\
  (forall ss y, srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> 0 <= T -> time (removelast ss) <= T ->
    forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= eps).
Proof.
  intros e0. destruct (e2_large (2 * (C0 * qpow (2 + Qabs T) n) / eps)) as [j4 [j40 J4]].
  destruct (e2_large (2 * (C0 * qpow (2 + Qabs T) n))) as [j2 [j20 J2]].
  pose proof Lx_nonneg as l0. set (g := Z.max j2 j4). assert (g0 : (0 <= g)%Z) by lia.
  exists (Lx + g)%Z. intros w N j [N1 NN] j0 Hg Hw.
  assert (Gb : 2 * (C0 * qpow (2 + Qabs T) n) <= 1 * e2 g) by (assert (e2 j2 <= e2 g) by (apply e2_mono; lia); lra).
  split; [lia|]. split; [apply (step_choice w g N j); auto; lia|].
  intros ss y E T0 Tl. apply (diam_small w g N j ltac:(lia) j0 N1 NN ltac:(lia) ltac:(lia) Gb ss y eps E T0 Tl).
  assert (X : 2 * (C0 * qpow (2 + Qabs T) n) / eps <= e2 g) by (apply (Qle_trans _ _ _ J4), e2_mono; lia).
  apply (Qmult_le_compat_r _ _ eps) in X; [|lra]. rewrite (Qmult_comm eps).
  assert (Qeq (2 * (C0 * qpow (2 + Qabs T) n) / eps * eps) (2 * (C0 * qpow (2 + Qabs T) n))) by (field; lra). lra.
Qed.

Lemma run_extends_bounded : exists c0, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c0 <= (j + 2) * Z.of_nat N)%Z -> (c0 + j <= w)%Z ->
  forall ss y, srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', srun (ivp := ivp) w N j (ss ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  destruct (params_large 1 eq_refl) as [c0 Hc]. exists c0. intros w N j HN' j0 Hg Hw ss y E Tl.
  destruct (proj1 (proj2 (Hc w N j HN' j0 Hg Hw)) ss y E Tl) as [s [y' St]].
  exists s, y'. rewrite srun_snoc, E. cbn [srun]. rewrite St, Z.eqb_refl. reflexivity.
Qed.
End Errors.
