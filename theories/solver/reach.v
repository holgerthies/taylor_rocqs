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
From Stdlib Require Import Setoid Classes.SetoidClass ConstructiveEpsilon.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean powers formalsolution polynomial mpolynomial polyivp coefficients transfer normedspace.
Require Import derivative odesolution polyode polystep ball ballreals rounding ballstep ballsolver real_solver.
Require Import correctness stepbounds error.
Local Open Scope Q_scope.
Local Infix "<=" := (CRle _) : algebra_scope.

Local Notation e2 k := (inject_Z (Z.shiftl 1 k)).

Lemma time_step w s tn l : (0 <= s <= w)%Z -> Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time l) ->
  Qeq (tn + Z.shiftl 1 (w - s) # Z.to_pos (Z.shiftl 1 w)) (time (l ++ (s :: nil))).
Proof.
  intros Hs Tn. rewrite time_snoc, <- Tn.
  assert (Ew : Z.shiftl 1 w = (Z.shiftl 1 (w - s) * Z.shiftl 1 s)%Z) by (rewrite !Z.shiftl_1_l, <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Ew. assert (0 < Z.shiftl 1 (w - s))%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  assert (0 < Z.shiftl 1 s)%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  set (A := Z.shiftl 1 (w - s)) in *. set (S' := Z.shiftl 1 s) in *.
  unfold Qeq. cbn [Qnum Qden QArith_base.Qplus]. rewrite !Pos2Z.inj_mul, !Z2Pos.id by lia. nia.
Qed.

(** * The solver reaches T *)
Section Reach.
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

Lemma steps_time w N j : forall k l tn y,
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  let '(b, l') := approx_run (ivp := ivp) T w N j k l tn y in b = true -> T <= time (map fst l').
Proof.
  induction k as [|k IH]; intros l tn y Tn; rewrite approx_run_eq; unfold rev'; rewrite <- !rev_alt;
    (destruct Qle_bool eqn:Q; [intros _; rewrite <- Tn; apply Qle_bool_iff, Q|]); [discriminate|].
  destruct next_step as [[s y']|] eqn:St; [|discriminate]. apply next_step_run, proj2, step_exp_range in St.
  apply IH. cbn [rev]. rewrite map_app. apply time_step; [exact St|exact Tn].
Qed.

Lemma steps_reach w N j : (0 <= w)%Z ->
  (forall ss y, srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
     exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) w N j y = Some (s, y')) ->
  forall k l tn y,
  srun (ivp := ivp) w N j (map fst (rev l)) (ball_y0 D w) = Some y ->
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  T <= time (map fst (rev l)) + inject_Z (Z.of_nat k) * (1 # Z.to_pos (Z.shiftl 1 w)) ->
  fst (approx_run (ivp := ivp) T w N j k l tn y) = true.
Proof.
  intros w0 SC. induction k as [|k IH]; intros l tn y E Tn Hk; rewrite approx_run_eq;
    destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q; try reflexivity;
    apply not_true_iff_false in Q; rewrite Qle_bool_iff, Tn in Q; apply Qnot_le_lt in Q.
  { change (inject_Z (Z.of_nat 0)) with 0 in Hk. lra. }
  destruct (SC _ y E (Qlt_le_weak _ _ Q)) as [s [y' St]]. rewrite St.
  pose proof (step_exp_range _ _ _ _ _ _ _ (proj2 (next_step_run _ _ _ _ _ _ _ _ St))) as Ss.
  apply IH; cbn [rev]; rewrite map_app; cbn [map fst].
  - rewrite srun_snoc, E. cbn [srun]. rewrite St, Z.eqb_refl. reflexivity.
  - apply time_step; [exact Ss|exact Tn].
  - rewrite time_snoc. rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus in Hk. change (inject_Z 1) with 1 in Hk.
    assert (1 # Z.to_pos (Z.shiftl 1 w) <= 1 # Z.to_pos (Z.shiftl 1 s)).
    { apply inv_le; [lia|]. rewrite <- (h_e2 w) by lia. apply Qmult_le_l'; [discriminate|apply e2_mono; lia]. }
    lra.
Qed.

Lemma steps_before w N j : forall k l tn y,
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  (forall m, (m < length l)%nat -> time (map fst (firstn m (rev l))) <= T) ->
  let l' := snd (approx_run (ivp := ivp) T w N j k l tn y) in
  forall m, (m < length l')%nat -> time (map fst (firstn m l')) <= T.
Proof.
  induction k as [|k IH]; intros l tn y Tn Hl; rewrite approx_run_eq; unfold rev'; rewrite <- !rev_alt;
    (destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q; [cbn [snd]; rewrite length_rev; exact Hl|]); [cbn [snd]; rewrite length_rev; exact Hl|].
  apply not_true_iff_false in Q. rewrite Qle_bool_iff, Tn in Q. apply Qnot_le_lt, Qlt_le_weak in Q.
  destruct next_step as [[s y']|] eqn:St; [|cbn [snd]; rewrite length_rev; exact Hl].
  apply next_step_run, proj2, step_exp_range in St. apply IH; cbn [rev].
  - rewrite map_app. apply time_step; [exact St|exact Tn].
  - intros m Hm. cbn [length] in Hm. rewrite firstn_app, length_rev. replace (m - length l)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. destruct (Nat.eq_dec m (length l)) as [->|]; [|apply Hl; lia].
    rewrite <- length_rev, firstn_all. exact Q.
Qed.

Theorem approx_run_reaches_bounded N eps : (1 <= N <= Nmax)%nat -> 0 <= T -> 0 < eps -> exists w j k, (0 <= w)%Z /\
  let l := snd (approx_run (ivp := ivp) T w N j k nil 0%Z (ball_y0 D w)) in
  T <= time (map fst l) /\
  forall m i, (m <= length l)%nat -> (i < S d)%nat -> diam w (tuple_nth i (last_ball (ball_y0 D w) (firstn m l)) (bt_zero w)) <= eps.
Proof.
  intros HN' T0 e0. destruct (params_large D HN Y T B HY HB eps e0) as [c0 Hc]. set (j := Z.max 0 c0). set (w := (c0 + j)%Z).
  destruct (Hc w N j HN' ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 [SC Sm]].
  set (k := Z.to_nat (Qceiling (T * e2 w))). exists w, j, k. split; [exact w0|]. intros l. split.
  - pose proof (steps_time w N j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    assert (Rt : fst (approx_run (ivp := ivp) T w N j k nil 0%Z (ball_y0 D w)) = true).
    { apply steps_reach; try reflexivity; [exact w0|exact SC|].
      change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
      apply (Qmult_le_r _ _ (e2 w)); [apply e2_pos, w0|]. rewrite <- Qmult_assoc, h_e2, Qmult_1_r by exact w0.
      apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. }
    unfold l. destruct approx_run as [b l']. exact (St Rt).
  - intros m i Hm Hi.
    pose proof (approx_run_is_run (ivp := ivp) D T w N j k nil 0%Z (ball_y0 D w)
                  ltac:(intros q; rewrite firstn_nil; reflexivity) eq_refl m) as R. fold l in R.
    apply (Sm _ _ R T0); [|exact Hi].
    destruct m as [|m]; [exact T0|]. rewrite <- firstn_map, removelast_firstn by (rewrite length_map; lia). rewrite firstn_map.
    apply (steps_before w N j k nil 0%Z (ball_y0 D w)); [reflexivity|cbn [length]; lia|exact Hm].
Qed.

Fixpoint attempt m (w j : Z) : Z * Z :=
  match m with O => (w, j) | S m' => attempt m' (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) end.

Lemma next_j_range w j : (j <= next_j (Nmax := Nmax) w j <= j + 1)%Z.
Proof. unfold next_j. destruct Nat.eqb; lia. Qed.

Lemma grow w : (20 <= w)%Z -> (w + 10 <= 3 * w / 2)%Z.
Proof. intros W. apply Z.div_le_lower_bound; lia. Qed.

Lemma attempt_range m : forall w j, (20 <= w)%Z ->
  (w + 10 * Z.of_nat m <= fst (attempt m w j))%Z /\ (j <= snd (attempt m w j) <= j + Z.of_nat m)%Z.
Proof.
  induction m as [|m IH]; intros w j W; cbn [attempt]; [cbn [fst snd]; lia|].
  pose proof (grow w W). pose proof (next_j_range w j).
  destruct (IH (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia)) as [Q1 Q2]. lia.
Qed.

Lemma attempt_j m p : forall w j, (20 <= w)%Z -> (3 * Z.of_nat Nmax <= w + 10 * Z.of_nat p)%Z ->
  (j + Z.of_nat m <= snd (attempt (p + m) w j))%Z.
Proof.
  induction p as [|p IH]; intros w j W Hp.
  - cbn [Nat.add]. revert w j W Hp. induction m as [|m IHm]; intros w j W Hp; cbn [attempt]; [cbn [snd]; lia|].
    pose proof (grow w W).
    assert (Ej : next_j (Nmax := Nmax) w j = (j + 1)%Z).
    { unfold next_j. replace (order Nmax w) with Nmax; [rewrite Nat.eqb_refl; reflexivity|].
      unfold order. pose proof (Z.div_le_upper_bound (- (2 * w)) 5 (- Z.of_nat Nmax) ltac:(lia) ltac:(lia)). lia. }
    rewrite Ej. specialize (IHm (3 * w / 2)%Z (j + 1)%Z ltac:(lia) ltac:(lia)). lia.
  - cbn [Nat.add attempt]. pose proof (grow w W). pose proof (next_j_range w j).
    specialize (IH (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma raise_prec_reach k wmax m : forall i w j, (20 <= w)%Z -> (m <= i)%nat ->
  (let '(w', j') := attempt m w j in (w' <= wmax)%Z /\
     fst (approx_run (ivp := ivp) T w' (order Nmax w') j' k nil 0%Z (ball_y0 D w')) = true) ->
  T <= time (map fst (snd (raise_prec (ivp := ivp) D T k wmax i w j))).
Proof.
  induction m as [|m IH]; intros i w j W Hi Hm.
  - cbn [attempt] in Hm. destruct Hm as [_ R].
    pose proof (steps_time w (order Nmax w) j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    destruct i; cbn [raise_prec]; cbv zeta;
      destruct approx_run as [b l]; cbn [fst] in R; subst b; exact (St eq_refl).
  - destruct i as [|i]; [lia|]. cbn [attempt] in Hm. pose proof (grow w W) as Gr.
    pose proof (proj1 (attempt_range m (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia))) as Rg.
    pose proof (steps_time w (order Nmax w) j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    cbn [raise_prec]. cbv zeta.
    destruct (approx_run T w _ _ k nil 0 (ball_y0 D w)) as [[|] l]; cbn [orb]; [exact (St eq_refl)|].
    assert (Lw : (3 * w / 2 <= wmax)%Z) by (destruct (attempt m _ _) as [w' j']; cbn [fst] in Rg; lia).
    destruct (Z.leb_spec wmax w) as [Hw|Hw]; [lia|]. unfold next_prec. rewrite Z.min_r by exact Lw.
    apply IH; [lia|lia|exact Hm].
Qed.

Theorem solver_reaches_bounded : exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat ->
  T <= time (snd (choose_steps D T k wmax)).
Proof.
  destruct (params_large D HN Y T B HY HB 1 eq_refl) as [c0 Hc]. set (w := start_prec (ivp := ivp) D T).
  assert (W : (20 <= w)%Z) by (unfold w, start_prec; lia).
  set (m := (Nmax + Z.to_nat c0)%nat).
  pose proof (attempt_range m w 0 W) as Rg. pose proof (attempt_j (Z.to_nat c0) Nmax w 0 W ltac:(lia)) as Rj. fold m in Rj.
  destruct (attempt m w 0) as [w' j'] eqn:Ea. cbn [fst snd] in Rg, Rj.
  assert (ON : (1 <= order Nmax w' <= Nmax)%nat) by (split; [apply order_pos; [exact HN|lia]|apply order_le]).
  destruct (Hc w' (order Nmax w') j' ON ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 [SC _]].
  exists w', (Z.to_nat (Qceiling (T * e2 w'))). intros wmax k Hw Hk.
  assert (Es : snd (choose_steps (ivp := ivp) D T k wmax) = map fst (snd (solve (ivp := ivp) D T k wmax)))
    by (unfold choose_steps; destruct solve; reflexivity).
  rewrite Es. unfold solve, first_prec. fold w. rewrite Z.max_r, Z.min_l by lia.
  apply (raise_prec_reach k wmax m); [exact W|lia|]. rewrite Ea. split; [exact Hw|].
  apply steps_reach; try reflexivity; [exact w0|exact SC|].
  change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
  apply (Qmult_le_r _ _ (e2 w')); [apply e2_pos; lia|]. rewrite <- Qmult_assoc, h_e2, Qmult_1_r by lia.
  apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia.
Qed.
End Reach.

Section Reaches.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := Ev) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)}.

Lemma bounded_solution {N} (D : ivp_data (E := Ev) ivp N) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists B, forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
    CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).
Proof.
  intros HY.
  destruct (differentiable_bounded _ _ _ _ (snd HY)) as [B [_ HB]].
  exists B. intros t It i Hi. rewrite (tuple_nth_default (Y t) i zero (vzero (CR := CR))) by lia.
  assert (Hi' : (i < S d)%nat) by lia.
  exact (CRle_trans _ _ _ (norm_le_max_norm (CR := CR) (Y t) i Hi') (HB t It)).
Qed.

(* if the solution exists on [0, T], then for every order N >= 1 there are w, j and k such that
   the run reaches T, and the diameters of all its balls are at most eps *)
Theorem approx_run_reaches {N} (D : ivp_data (E := Ev) ivp N) (Y : CRcarrier CR -> @tuple (S d) Ev) (T eps : Q) :
  (1 <= N)%nat -> 0 <= T -> 0 < eps ->
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w j k, (0 <= w)%Z /\
    let l := snd (approx_run (Bt := Bt) (ivp := ivp) T w N j k nil 0%Z (ball_y0 D w)) in
    T <= time (map fst l) /\
    forall m i, (m <= length l)%nat -> (i < S d)%nat ->
      bt_diam w (tuple_nth i (last_ball (ball_y0 D w) (firstn m l)) (bt_zero w)) <= eps.
Proof.
  intros HN T0 e0 HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (approx_run_reaches_bounded D HN Y T B HY HB N eps (conj HN (le_n N)) T0 e0).
Qed.

Context {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

Lemma run_extends (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists c, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c <= (j + 2) * Z.of_nat N)%Z -> (c + j <= w)%Z ->
    forall ss y, srun (ivp := ivp) w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
    exists s y', srun (ivp := ivp) w N j (ss ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  intros HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (run_extends_bounded D HN Y T B HY HB).
Qed.

Theorem solver_reaches (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> T <= time (snd (choose_steps D T k wmax)).
Proof.
  intros HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (solver_reaches_bounded D HN Y T B HY HB).
Qed.

Theorem solution_iff_reaches (HN : (1 <= Nmax)%nat) (T : Q) : 0 < T ->
  let sol := { Y : CRcarrier CR -> @tuple (S d) Ev &
    ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y } in
  let reached := exists wmax k, T <= time (snd (choose_steps D T k wmax)) in
  (sol -> reached) * (reached -> sol).
Proof.
  intros T0 sol reached.
  assert (Sd : forall wmax k, T <= time (snd (choose_steps D T k wmax)) -> sol).
  { intros wmax k R. pose proof (solve_correct (Bt := Bt) D T k wmax) as C. unfold choose_steps in R.
    destruct (solve D T k wmax) as [w l]. cbn [snd] in R.
    destruct C as [Y [HY _]].
    { destruct l; [|cbn [length]; lia]. exfalso. change (T <= 0) in R. lra. }
    exists Y. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ HY); try reflexivity.
    apply archimedean.Qle, R. }
  split.
  - intros [Y HY]. destruct (solver_reaches HN Y T HY) as [w0 [k0 HR]].
    exists w0, k0. apply HR; [apply Z.le_refl|apply le_n].
  - intros R.
    destruct (constructive_indefinite_ground_description_nat
      (fun n => T <= time (snd (choose_steps D T n (Z.of_nat n))))) as [n Hn].
    + intros n. destruct (Qlt_le_dec (time (snd (choose_steps D T n (Z.of_nat n)))) T); [right; lra|left; auto].
    + destruct R as [wmax [k R]]. destruct (Sd wmax k R) as [Y HY].
      destruct (solver_reaches HN Y T HY) as [w0 [k0 HR]].
      exists (Nat.max (Z.to_nat w0) k0). apply HR; lia.
    + exact (Sd _ _ Hn).
Qed.
End Reaches.

Corollary solver_reaches_real {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax) (HN : (1 <= Nmax)%nat)
  (Y : BR -> @tuple (S d) BR) (T : Q) :
  ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> T <= time (snd (choose_steps (Bt := ball) D T k wmax)).
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := ball) D HN Y T). Qed.
