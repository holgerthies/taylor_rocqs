(*
   The solver reaches every time up to which the solution exists

   Definitions:
     attempt m w j == precision and j after m attempts

   Main results:
     run_extends : for enough precision, every run before T can be extended by a step
     solver_reaches : if the solution exists on [0, T], then choose_steps reaches T for
         large enough bounds on the precision and the number of steps
     approx_run_reaches : and for every order N >= 1 and eps > 0 there are parameters such that
         approx_run reaches T and all its balls have diameter at most eps
     solution_iff_reaches : a solution on [0, T] exists if and only if choose_steps
         reaches T for some bounds
     solver_reaches_real : the case of real problems
*)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass Classes.CRelationClasses ConstructiveEpsilon.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean powers formalsolution polynomial mpolynomial polyivp coefficients transfer normedspace.
Require Import derivative odesolution polyode polystep ball ballreals rounding ballstep ballsolver real_solver.
Require Import correctness stepbounds error.
Local Open Scope Q_scope.
Local Infix "<=" := (CRle _) : algebra_scope.

Local Notation e2 k := (inject_Z (Z.shiftl 1 k)).

(** * The solver reaches T *)
Section Reach.
Context `{CR : ConstructiveReals}.
Local Abbreviation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{BA : !BallApprox E Bt}
  `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := E) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf E} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound (CR := CR) (E := E) (Bt := Bt) (C := Cf)}.
#[local] Existing Instance bt_setoid.
Local Notation bounded := (bounded (CR := CR) (E := E) (Bt := Bt)).
Local Notation real_bounded := (rounding.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation diam := (bt_diam (Bt := Bt)).
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} (D : ivp_data (E := E) ivp) {Nmax : nat}.
Hypothesis HN : (1 <= Nmax)%nat.
Variables (Y : R -> E^(S d)) (T B : Q).
Hypothesis HY : is_solution D T Y.
Hypothesis HB : forall t, in_interval (inject_Q 0) (inject_Q T) t ->
  forall i, (i <= d)%nat -> (`|(Y t)\_i| <= inject_Q B)%alg.

Lemma steps_time w N j : forall k l tn y,
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  let '(b, l') := approx_run_aux (ivp := ivp) T w N j k l tn y in b = true -> T <= time (map fst l').
Proof.
  induction k as [|k IH]; intros l tn y Tn; rewrite approx_run_aux_eq; unfold rev'; rewrite <- !rev_alt;
    (destruct Qle_bool eqn:Q; [intros _; rewrite <- Tn; apply Qle_bool_iff, Q|]); [discriminate|].
  destruct next_step as [[s y']|] eqn:St; [|discriminate]. apply next_step_run, proj2, step_exp_range in St.
  apply IH. cbn [rev]. rewrite map_app. apply time_step; [exact St|exact Tn].
Qed.

Lemma steps_reach w N j : (0 <= w)%Z ->
  (forall steps y, srun (ivp := ivp) w N j steps (ball_y0 D w) = Some y -> time steps <= T ->
     exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j y = Some (s, y')) ->
  forall k l tn y,
  srun (ivp := ivp) w N j (map fst (rev l)) (ball_y0 D w) = Some y ->
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  T <= time (map fst (rev l)) + inject_Z (Z.of_nat k) * (step_length w) ->
  fst (approx_run_aux (ivp := ivp) T w N j k l tn y) = true.
Proof.
  intros w0 SC. induction k as [|k IH]; intros l tn y Hrun Tn Hk; rewrite approx_run_aux_eq;
    destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q; try reflexivity;
    apply not_true_iff_false in Q; rewrite Qle_bool_iff, Tn in Q; apply Qnot_le_lt in Q.
  { change (inject_Z (Z.of_nat 0)) with 0 in Hk. lra. }
  destruct (SC _ y Hrun (Qlt_le_weak _ _ Q)) as [s [y' St]]. rewrite St.
  pose proof (step_exp_range _ _ _ _ _ _ _ (proj2 (next_step_run _ _ _ _ _ _ _ _ St))) as Ss.
  apply IH; cbn [rev]; rewrite map_app; cbn [map fst].
  - rewrite srun_snoc, Hrun. cbn [srun]. rewrite St, Z.eqb_refl. reflexivity.
  - apply time_step; [exact Ss|exact Tn].
  - rewrite time_snoc. rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus in Hk. change (inject_Z 1) with 1 in Hk.
    assert (step_length w <= step_length s).
    { apply inv_le; [lia|]. rewrite <- (h_e2 w) by lia. apply Qmult_le_l'; [discriminate|apply e2_mono; lia]. }
    lra.
Qed.

Lemma approx_run_reaches_bounded N eps :
  (1 <= N <= Nmax)%nat ->
  0 <= T ->
  0 < eps ->
  exists w j k, (0 <= w)%Z /\
    let l := snd (approx_run (Bt := Bt) D T w N j k) in
    T <= end_time l /\
    forall i, (i <= length l)%nat -> max_diam w (run_ball D w l i) <= eps.
Proof.
  intros HN' T0 e0. destruct (params_large D HN Y T B HY HB eps e0) as [c0 Hc].
  set (j := Z.max 0 c0). set (w := (c0 + j)%Z).
  destruct (Hc w N j HN' ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 [SC Sm]].
  set (k := Z.to_nat (Qceiling (T * e2 w))).
  exists w, j, k. split; [exact w0|]. intros l. split.
  - pose proof (steps_time w N j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    assert (Rt : fst (approx_run (Bt := Bt) D T w N j k) = true).
    { apply steps_reach; try reflexivity; [exact w0|exact SC|].
      change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
      apply (Qmult_le_r _ _ (e2 w)); [apply e2_pos, w0|].
      rewrite <- Qmult_assoc, h_e2, Qmult_1_r by exact w0.
      apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. }
    unfold end_time, l. unfold approx_run in *. destruct approx_run_aux as [b l']. exact (St Rt).
  - intros i Hi. apply max_diam_le; [apply Qlt_le_weak, e0|].
    apply (Sm _ _ (approx_run_is_run D T w N j k i) T0). fold l.
    exact (run_before D T w N j k i T0 Hi).
Qed.

Fixpoint attempt m (w j : Z) : Z * Z :=
  match m with O => (w, j) | S m' => attempt m' (3 * w / 2)%Z (next_j Nmax w j) end.

Lemma next_j_range w j : (j <= next_j Nmax w j <= j + 1)%Z.
Proof. unfold next_j. destruct Nat.eqb; lia. Qed.

Lemma grow w : (20 <= w)%Z -> (w + 10 <= 3 * w / 2)%Z.
Proof. intros W. apply Z.div_le_lower_bound; lia. Qed.

Lemma attempt_range m : forall w j, (20 <= w)%Z ->
  (w + 10 * Z.of_nat m <= fst (attempt m w j))%Z /\ (j <= snd (attempt m w j) <= j + Z.of_nat m)%Z.
Proof.
  induction m as [|m IH]; intros w j W; cbn [attempt]; [cbn [fst snd]; lia|].
  pose proof (grow w W). pose proof (next_j_range w j).
  destruct (IH (3 * w / 2)%Z (next_j Nmax w j) ltac:(lia)) as [Q1 Q2]. lia.
Qed.

Lemma attempt_j m p : forall w j, (20 <= w)%Z -> (3 * Z.of_nat Nmax <= w + 10 * Z.of_nat p)%Z ->
  (j + Z.of_nat m <= snd (attempt (p + m) w j))%Z.
Proof.
  induction p as [|p IH]; intros w j W Hp.
  - cbn [Nat.add]. revert w j W Hp. induction m as [|m IHm]; intros w j W Hp; cbn [attempt]; [cbn [snd]; lia|].
    pose proof (grow w W).
    assert (Ej : next_j Nmax w j = (j + 1)%Z).
    { unfold next_j. replace (order Nmax w) with Nmax; [rewrite Nat.eqb_refl; reflexivity|].
      unfold order. pose proof (Z.div_le_upper_bound (- (2 * w)) 5 (- Z.of_nat Nmax) ltac:(lia) ltac:(lia)). lia. }
    rewrite Ej. specialize (IHm (3 * w / 2)%Z (j + 1)%Z ltac:(lia) ltac:(lia)). lia.
  - cbn [Nat.add attempt]. pose proof (grow w W). pose proof (next_j_range w j).
    specialize (IH (3 * w / 2)%Z (next_j Nmax w j) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma raise_prec_reach k wmax m : forall i w j, (20 <= w)%Z -> (m <= i)%nat ->
  (let '(w', j') := attempt m w j in (w' <= wmax)%Z /\
     fst (approx_run (Bt := Bt) D T w' (order Nmax w') j' k) = true) ->
  T <= time (map fst (snd (raise_prec (ivp := ivp) D T Nmax k wmax i w j))).
Proof.
  induction m as [|m IH]; intros i w j W Hi Hm.
  - cbn [attempt] in Hm. destruct Hm as [_ R].
    pose proof (steps_time w (order Nmax w) j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    destruct i; cbn [raise_prec]; cbv zeta;
      unfold approx_run in *; destruct approx_run_aux as [b l]; cbn [fst] in R; subst b; exact (St eq_refl).
  - destruct i as [|i]; [lia|]. cbn [attempt] in Hm. pose proof (grow w W) as Gr.
    pose proof (proj1 (attempt_range m (3 * w / 2)%Z (next_j Nmax w j) ltac:(lia))) as Rg.
    pose proof (steps_time w (order Nmax w) j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    cbn [raise_prec]. cbv zeta.
    unfold approx_run at 1. destruct (approx_run_aux T w _ _ k nil 0 (ball_y0 D w)) as [[|] l]; cbn [orb]; [exact (St eq_refl)|].
    assert (Lw : (3 * w / 2 <= wmax)%Z) by (destruct (attempt m _ _) as [w' j']; cbn [fst] in Rg; lia).
    destruct (Z.leb_spec wmax w) as [Hw|Hw]; [lia|]. unfold next_prec. rewrite Z.min_r by exact Lw.
    apply IH; [lia|lia|exact Hm].
Qed.

Lemma solver_reaches_bounded : exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat ->
  T <= time (snd (choose_steps D T Nmax k wmax)).
Proof.
  destruct (params_large D HN Y T B HY HB 1 eq_refl) as [c0 Hc]. set (w := 30%Z).
  assert (W : (20 <= w)%Z) by (unfold w; lia).
  set (m := (Nmax + Z.to_nat c0)%nat).
  pose proof (attempt_range m w 0 W) as Rg. pose proof (attempt_j (Z.to_nat c0) Nmax w 0 W ltac:(lia)) as Rj. fold m in Rj.
  destruct (attempt m w 0) as [w' j'] eqn:Ea. cbn [fst snd] in Rg, Rj.
  assert (ON : (1 <= order Nmax w' <= Nmax)%nat) by (split; [apply order_pos; [exact HN|lia]|apply order_le]).
  destruct (Hc w' (order Nmax w') j' ON ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 [SC _]].
  exists w', (Z.to_nat (Qceiling (T * e2 w'))). intros wmax k Hw Hk.
  assert (Es : snd (choose_steps (ivp := ivp) D T Nmax k wmax) = map fst (snd (solve (ivp := ivp) D T Nmax k wmax)))
    by (unfold choose_steps; destruct solve; reflexivity).
  rewrite Es. unfold solve, first_prec. change 30%Z with w. rewrite Z.max_r, Z.min_l by lia.
  apply (raise_prec_reach k wmax m); [exact W|lia|]. rewrite Ea. split; [exact Hw|].
  apply steps_reach; try reflexivity; [exact w0|exact SC|].
  change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
  apply (Qmult_le_r _ _ (e2 w')); [apply e2_pos; lia|]. rewrite <- Qmult_assoc, h_e2, Qmult_1_r by lia.
  apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia.
Qed.
End Reach.

Section Reaches.
Context `{CR : ConstructiveReals}.
Local Abbreviation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{BA : !BallApprox E Bt}
  `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := E) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf E} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound (CR := CR) (E := E) (Bt := Bt) (C := Cf)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)}.

(* if the solution exists on [0, T], then for every order N >= 1 there are w, j and k such that
   the run reaches T, and the diameters of all its balls are at most eps *)
Theorem approx_run_reaches (D : ivp_data (E := E) ivp) (Y : R -> E^(S d)) (T eps : Q) (N : nat) :
  (1 <= N)%nat ->
  0 <= T ->
  0 < eps ->
  is_solution D T Y ->
  exists w j k, (0 <= w)%Z /\
    let l := snd (approx_run (Bt := Bt) D T w N j k) in
    T <= end_time l /\
    forall i, (i <= length l)%nat -> max_diam w (run_ball D w l i) <= eps.
Proof.
  intros HN T0 e0 HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (approx_run_reaches_bounded D HN Y T B HY HB N eps (conj HN (le_n N)) T0 e0).
Qed.

Context (D : ivp_data (E := E) ivp) {Nmax : nat}.

Lemma run_extends (HN : (1 <= Nmax)%nat) (Y : R -> E^(S d)) (T : Q) :
  is_solution D T Y ->
  exists c, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c <= (j + 2) * Z.of_nat N)%Z -> (c + j <= w)%Z ->
    forall steps y, srun (ivp := ivp) w N j steps (ball_y0 D w) = Some y -> time steps <= T ->
    exists s y', srun (ivp := ivp) w N j (steps ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  intros HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (run_extends_bounded D HN Y T B HY HB).
Qed.

Theorem solver_reaches (Y : R -> E^(S d)) (T : Q) :
  (1 <= Nmax)%nat ->
  is_solution D T Y ->
  exists w0 k0, forall wmax k,
    (w0 <= wmax)%Z ->
    (k0 <= k)%nat ->
    T <= time (snd (choose_steps (Bt := Bt) D T Nmax k wmax)).
Proof.
  intros HN HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (solver_reaches_bounded D HN Y T B HY HB).
Qed.

Theorem solution_iff_reaches (T : Q) :
  (1 <= Nmax)%nat ->
  0 < T ->
  iffT { Y & is_solution D T Y }
       (exists wmax k, T <= time (snd (choose_steps (Bt := Bt) D T Nmax k wmax))).
Proof.
  intros HN T0.
  assert (Sd : forall wmax k, T <= time (snd (choose_steps (Bt := Bt) D T Nmax k wmax)) -> { Y & is_solution D T Y }).
  { intros wmax k R. pose proof (solve_correct (Bt := Bt) D T Nmax k wmax) as C. unfold choose_steps in R.
    destruct (solve D T Nmax k wmax) as [w l]. cbn [snd] in R.
    destruct C as [Y [HY _]].
    { destruct l; [|cbn [length]; lia]. exfalso. change (T <= 0) in R. lra. }
    exists Y. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ HY); try reflexivity.
    apply archimedean.Qle, R. }
  split.
  - intros [Y HY]. destruct (solver_reaches Y T HN HY) as [w0 [k0 HR]].
    exists w0, k0. apply HR; [apply Z.le_refl|apply le_n].
  - intros R.
    destruct (constructive_indefinite_ground_description_nat
      (fun n => T <= time (snd (choose_steps D T Nmax n (Z.of_nat n))))) as [n Hn].
    + intros n. destruct (Qlt_le_dec (time (snd (choose_steps D T Nmax n (Z.of_nat n)))) T); [right; lra|left; auto].
    + destruct R as [wmax [k R]]. destruct (Sd wmax k R) as [Y HY].
      destruct (solver_reaches Y T HN HY) as [w0 [k0 HR]].
      exists (Nat.max (Z.to_nat w0) k0). apply HR; lia.
    + exact (Sd _ _ Hn).
Qed.
End Reaches.

Corollary solver_reaches_real {d} {ivp : APIVP (C := Qr) (d := S d)}
  (D : ivp_data (E := BR) ivp) (Y : BR -> BR^(S d)) (T : Q) (Nmax : nat) :
  (1 <= Nmax)%nat ->
  is_solution D T Y ->
  exists w0 k0, forall wmax k,
    (w0 <= wmax)%Z ->
    (k0 <= k)%nat ->
    T <= time (snd (choose_steps (Bt := ball) D T Nmax k wmax)).
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := ball) D Y T). Qed.
