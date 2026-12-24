(* The solution of one step at any time, and one solution for a whole run. *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers polynomial normedspace derivative.
Require Import powerseries odesolution polystep.

(* The solution of one step from (t_k, y_k):  step_solution t_k y_k s = y_k + sol(s - t_k)
   (polystep.v), a function from real time to E^(d+1) for a complete normed algebra E.  It starts at y_k and solves the ODE on
   [t_k - r_k, t_k + r_k],
   r_k = rad p y_k k (polystep.v) for the weight exponent k of the step. *)
Section Trajectory.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* a derivative on [-r, r], shifted to [a - r, a + r] *)
Lemma is_derivative_shift {V} `{NormedSpace (CR := CR) V} (g g' : R -> V) a r : is_derivative g g' (- r) r ->
  is_derivative (fun s => g (s - a)) (fun s => g' (s - a)) (a - r) (a + r).
Proof.
  intros D eps He. destruct (D eps He) as [del [Hd ms]]. real_bound ms. exists del. split; [exact Hd|].
  apply deriv_bound_intro. intros x y [X0 X1] [Y0 Y1] Hxy.
  assert (I : forall z, a - r <= z -> z <= a + r -> in_interval (- r) r (z - a)).
  { intros z Z0 Z1. split.
    - setoid_replace (- r) with (a - r - a) by ring. apply le_plus_compat. auto.
    - setoid_replace r with (a + r - a) by ring. apply le_plus_compat. auto. }
  assert (E : y - a - (x - a) == y - x) by ring.
  pose proof (ms (x - a) (y - a) (I x X0 X1) (I y Y0 Y1) ltac:(rewrite E; auto)) as B.
  rewrite E in B. exact B.
Qed.

Lemma opp_le0 r : 0 <= r -> - r <= 0.
Proof.
  intros Hr. setoid_replace (- r) with (0 - r) by ring. setoid_replace (0 : R) with (r - r) at 2 by ring.
  apply le_plus_compat. auto.
Qed.

(* the state space: a complete normed algebra E *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

(* the solution of the step from (t0, y0) *)
Definition step_solution kw t0 y0 s : E^(S d) := Ysol d p y0 (qpow 2 kw) (s - t0).

Lemma step_solution_start kw t0 y0 : step_solution kw t0 y0 t0 == y0.
Proof.
  unfold step_solution, Ysol. rewrite (sol_proper d p y0 (qpow 2 kw) _ 0) by ring. rewrite sol_zero. change (y0 + 0 == y0). apply add0.
Qed.

Lemma step_solution_ode kw t0 y0 :
  ode_solution (poly_field p) (t0 - rad d p y0 (qpow 2 kw)) (t0 + rad d p y0 (qpow 2 kw)) (step_solution kw t0 y0).
Proof. exact (is_derivative_shift _ _ t0 _ (solution_is_ode d p y0 (qpow 2 kw))). Qed.

Lemma step_solution_deriv kw t0 y0 i : (i <= d)%nat ->
  is_derivative (fun s => tuple_nth i (step_solution kw t0 y0 s) 0) (fun s => (tuple_nth i p 0).[step_solution kw t0 y0 s])
             (t0 - rad d p y0 (qpow 2 kw)) (t0 + rad d p y0 (qpow 2 kw)).
Proof. intros Hi. exact (fst (poly_solution p _ _ _) (step_solution_ode kw t0 y0) i Hi). Qed.

(* on the step itself, [t0, t0 + r] *)
Lemma step_solution_deriv_step kw t0 y0 i : (i <= d)%nat ->
  is_derivative (fun s => tuple_nth i (step_solution kw t0 y0 s) 0) (fun s => (tuple_nth i p 0).[step_solution kw t0 y0 s])
             t0 (t0 + rad d p y0 (qpow 2 kw)).
Proof.
  intros Hi. refine (is_derivative_restrict _ _ _ _ _ _ _ (le_refl _) (step_solution_deriv kw t0 y0 i Hi)).
  setoid_replace (t0 - rad d p y0 (qpow 2 kw)) with (t0 + - rad d p y0 (qpow 2 kw)) by ring. setoid_replace t0 with (t0 + 0) at 2 by ring.
  apply le_le_plus_le; [apply le_refl|]. apply opp_le0, (rad_nonneg d p y0 (qpow 2 kw)).
Qed.

End Trajectory.

(* run_curve: one solution for a whole run, given by points pt k and rational step
   sizes hs k with 0 < h_k <= r(pt k) and pt (k+1) = (step solution from pt k)(h_k);
   the steps are glued one after the other with ode_glue. *)

Section Run.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing2: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
(* the state space: a complete normed algebra E *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

(* a rational lower bound of the step size: r = 1 / (4 R) >= 1 / (4 (upper R + 1)),
   for the weight exponent kw *)
Definition rad_lower kw y : Q := Qinv (4 * qnat (S (upper (Rb d p y (qpow 2 kw))))).

Lemma rad_lower_pos kw y : Qlt 0 (rad_lower kw y).
Proof. apply Qinv_lt_0_compat. rewrite qnat_S. pose proof (qnat_nonneg (upper (Rb d p y (qpow 2 kw)))). lra. Qed.

Lemma rad_lower_le kw y : inject_Q (rad_lower kw y) <= rad d p y (qpow 2 kw).
Proof.
  set (u := upper (Rb d p y (qpow 2 kw))). set (N := inject_Q (qnat (S u))).
  assert (RN : Rb d p y (qpow 2 kw) <= N).
  { apply (le_trans _ _ _ (upper_spec _)). fold u. rewrite ntimes_spec, mul1, embNatQ.
    apply archimedean.Qle. change (qnat u <= qnat (S u))%Q. rewrite qnat_S. lra. }
  assert (F0 : (0 : R) <= inject_Q 4) by (apply inject_Q_nonneg; discriminate).
  assert (R0 : 0 <= inject_Q 4 * rad d p y (qpow 2 kw)) by (apply mul_pos_pos; [exact F0|apply (rad_nonneg d p y (qpow 2 kw))]).
  assert (One : 1 <= inject_Q 4 * rad d p y (qpow 2 kw) * N).
  { pose proof (rad_spec d p y (qpow 2 kw)) as E0.
    apply (le_trans _ (inject_Q 4 * rad d p y (qpow 2 kw) * Rb d p y (qpow 2 kw))).
    - setoid_replace (inject_Q 4 * rad d p y (qpow 2 kw) * Rb d p y (qpow 2 kw)) with (inject_Q 4 * Rb d p y (qpow 2 kw) * rad d p y (qpow 2 kw)) by ring.
      rewrite E0. apply le_refl.
    - apply mul_le_compat_pos; auto. }
  assert (I0 : 0 <= inject_Q (rad_lower kw y)) by (apply inject_Q_nonneg, Qlt_le_weak, rad_lower_pos).
  assert (Einv : inject_Q (rad_lower kw y) * (inject_Q 4 * N) == 1).
  { unfold N. rewrite <- Q1, <- !archimedean.Qmult. apply iq_eq. unfold rad_lower.
    rewrite Qmult_comm. apply Qmult_inv_r. intro Z. rewrite qnat_S in Z. fold u in Z. pose proof (qnat_nonneg u). lra. }
  apply (le_trans _ (inject_Q (rad_lower kw y) * (inject_Q 4 * rad d p y (qpow 2 kw) * N))).
  - setoid_replace (inject_Q (rad_lower kw y)) with (inject_Q (rad_lower kw y) * 1) at 1 by ring. apply mul_le_compat_pos; auto.
  - setoid_replace (inject_Q (rad_lower kw y) * (inject_Q 4 * rad d p y (qpow 2 kw) * N)) with (rad d p y (qpow 2 kw) * (inject_Q (rad_lower kw y) * (inject_Q 4 * N))) by ring.
    rewrite Einv, mul1. apply le_refl.
Qed.

(* the run: points pt k, step sizes h k, weight exponents ks k; valid for the steps k < n *)
Variables (pt : nat -> E^(S d)) (hs : nat -> Q) (ks : nat -> nat) (n : nat).
Definition h k := inject_Q (hs k).
Hypothesis hs_pos : forall k, (k < n)%nat -> Qlt 0 (hs k).
Hypothesis h_rad : forall k, (k < n)%nat -> h k <= rad d p (pt k) (qpow 2 (ks k)).
Hypothesis pt_next : forall k i, (k < n)%nat -> (i <= d)%nat ->
  tuple_nth i (Ysol d p (pt k) (qpow 2 (ks k)) (h k)) 0 == tuple_nth i (pt (S k)) 0.

Lemma h_nonneg k : (k < n)%nat -> 0 <= h k.
Proof. intros K. apply inject_Q_nonneg, Qlt_le_weak, hs_pos, K. Qed.

(* the times of the run *)
Fixpoint run_end m k s := match m with O => s | S m => run_end m (S k) (s + h k) end.

Lemma le_add_h s k : (k < n)%nat -> s <= s + h k.
Proof. intros K. apply sub_le. setoid_replace (s + h k - s) with (h k) by ring. apply h_nonneg, K. Qed.

Lemma run_end_ge m : forall k s, (k + m <= n)%nat -> s <= run_end m k s.
Proof. induction m; intros k s K; simpl; [apply le_refl|]. apply (le_trans _ _ _ (le_add_h s k ltac:(lia))). apply IHm. lia. Qed.

Lemma run_end_app a b : forall k s, run_end (a + b) k s = run_end b (k + a) (run_end a k s).
Proof.
  induction a; intros k s; simpl; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IHa. replace (S k + a)%nat with (k + S a)%nat by lia. reflexivity.
Qed.

(* the step from (s, pt k) solves the ODE on [s, s + h k] and ends at pt (k + 1) *)
Lemma step_ode k s : (k < n)%nat -> ode_solution (poly_field p) s (s + h k) (step_solution d p (ks k) s (pt k)).
Proof.
  intros K. apply poly_solution. intros i Hi.
  apply (is_derivative_restrict _ _ s (s + rad d p (pt k) (qpow 2 (ks k)))); [apply le_refl| |apply step_solution_deriv_step, Hi].
  apply le_le_plus_le; [apply le_refl|apply h_rad, K].
Defined.

Lemma step_end k s : (k < n)%nat -> step_solution d p (ks k) s (pt k) (s + h k) == pt (S k).
Proof.
  intros K. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. unfold step_solution.
  rewrite <- (pt_next k i K ltac:(lia)). unfold Ysol.
  rewrite (sol_proper d p (pt k) (qpow 2 (ks k)) (s + h k - s) (h k)) by ring. reflexivity.
Qed.

(* the run of m steps from step k at time s: the steps glued one after the other *)
Fixpoint run_curve m k s : R -> E^(S d) :=
  match m with
  | O => fun _ => pt k
  | S O => fun t => step_solution d p (ks k) s (pt k) (s + interval_proj (h k) (t - s))
  | S m' => glue (step_solution d p (ks k) s (pt k)) (run_curve m' (S k) (s + h k)) s (s + h k) (run_end m' (S k) (s + h k))
  end.

(* it solves the ODE on [s, end of the run] and passes through the points of the run *)
Theorem run_curve_ode m : forall k s, (k + S m <= n)%nat ->
  ode_solution (poly_field p) s (run_end (S m) k s) (run_curve (S m) k s) *
  (forall j, (j <= S m)%nat -> run_curve (S m) k s (run_end j k s) == pt (k + j)).
Proof.
  induction m as [|m IH]; intros k s K.
  - assert (Hk : (k < n)%nat) by lia. pose proof (step_ode k s Hk) as D.
    assert (C : forall t, in_interval s (s + h k) t -> s + interval_proj (h k) (t - s) == t).
    { intros t [T0 T1]. rewrite interval_proj_id; [ring|]. split; [apply sub_nonneg, T0|]. apply sub_le.
      setoid_replace (h k - (t - s)) with (s + h k - t) by ring. apply sub_nonneg, T1. }
    assert (Is : in_interval s (s + h k) s) by (split; [apply le_refl|apply le_add_h, Hk]).
    assert (Ie : in_interval s (s + h k) (s + h k)) by (split; [apply le_add_h, Hk|apply le_refl]).
    assert (V : forall t, in_interval s (s + h k) t -> run_curve 1 k s t == step_solution d p (ks k) s (pt k) t).
    { intros t T. cbn [run_curve]. apply (deriv_proper _ _ _ _ D); [|exact T|apply C, T].
      unfold in_interval. rewrite (C t T). exact T. }
    split.
    + cbn [run_end]. refine (is_derivative_ext_on _ _ _ _ _ _ _ _ D); intros t T;
        [symmetry; apply V, T|apply (poly_field_proper p); symmetry; apply V, T].
    + intros [|[|j]] J; [|cbn [run_end]|lia].
      * rewrite Nat.add_0_r. cbn [run_end]. rewrite (V s Is). apply step_solution_start.
      * rewrite (V _ Ie), step_end by exact Hk. rewrite Nat.add_1_r. reflexivity.
  - assert (Hk : (k < n)%nat) by lia. pose proof (step_ode k s Hk) as D1.
    destruct (IH (S k) (s + h k) ltac:(lia)) as [D2 P2].
    set (b := s + h k) in *. set (c := run_end (S m) (S k) b).
    assert (Lb : inject_Q (hs k) <= b - s) by (unfold b; setoid_replace (s + h k - s) with (h k) by ring; apply le_refl).
    assert (Lc : inject_Q (hs (S k)) <= c - b).
    { unfold c. change (run_end (S m) (S k) b) with (run_end m (S (S k)) (b + h (S k))).
      apply (le_trans _ (h (S k))); [apply le_refl|]. apply sub_le.
      setoid_replace (run_end m (S (S k)) (b + h (S k)) - b - h (S k)) with (run_end m (S (S k)) (b + h (S k)) - (b + h (S k))) by ring.
      apply sub_nonneg, run_end_ge. lia. }
    assert (E12 : step_solution d p (ks k) s (pt k) b == run_curve (S m) (S k) b b).
    { unfold b. rewrite step_end by exact Hk. symmetry.
      transitivity (pt (S k + 0)); [exact (P2 0%nat ltac:(lia))|rewrite Nat.add_0_r; reflexivity]. }
    destruct (ode_glue (poly_field p) (poly_field_proper p) (step_solution d p (ks k) s (pt k)) (run_curve (S m) (S k) b)
                s b c (gap_lt _ _ _ (hs_pos k Hk) Lb) (gap_lt _ _ _ (hs_pos (S k) ltac:(lia)) Lc) D1 D2 E12) as [DG [GL GR]].
    change (run_curve (S (S m)) k s) with (glue (step_solution d p (ks k) s (pt k)) (run_curve (S m) (S k) b) s b c).
    split; [exact DG|]. intros [|j] J.
    + rewrite Nat.add_0_r. change (run_end 0 k s) with s. rewrite GL; [apply step_solution_start|].
      split; [apply le_refl|apply le_add_h, Hk].
    + change (run_end (S j) k s) with (run_end j (S k) b).
      assert (Ec : c = run_end (S m - j) (S k + j) (run_end j (S k) b)) by (unfold c; rewrite <- run_end_app; f_equal; lia).
      rewrite GR.
      * replace (k + S j)%nat with (S k + j)%nat by lia. apply P2. lia.
      * split; [apply run_end_ge; lia|]. rewrite Ec. apply run_end_ge. lia.
Defined.

Lemma run_curve_points_le m t0 : (m <= n)%nat -> forall k, (k <= m)%nat -> run_curve m 0 t0 (run_end k 0 t0) == pt k.
Proof.
  intros M k K. destruct m as [|m].
  - assert (k = 0%nat) by lia. subst k. reflexivity.
  - exact (snd (run_curve_ode m 0 t0 ltac:(lia)) k K).
Qed.

(* the run of n steps from (t0, pt 0): run_curve n 0 t0 passes through all points
   (run_end k 0 t0, pt k) and solves y' = p(y) on [t0, run_end n 0 t0] *)
Theorem run_curve_points t0 k : (k <= n)%nat -> run_curve n 0 t0 (run_end k 0 t0) == pt k.
Proof. apply run_curve_points_le, Nat.le_refl. Qed.

Theorem run_curve_deriv t0 : (0 < n)%nat -> ode_solution (poly_field p) t0 (run_end n 0 t0) (run_curve n 0 t0).
Proof.
  intros N. assert (En : n = S (n - 1)) by lia. rewrite En.
  exact (fst (run_curve_ode (n - 1) 0 t0 ltac:(lia))).
Defined.
End Run.
