(*
   Exact runs: the solution along a sequence of steps

   Definitions:
     step_solution t0 y0 == the solution of one step from (t0, y0), as a function of
         time
     exact_run p y0 rho h k == the point y_k after k steps from y_0: y_(k+1) is the value of
         the local solution with initial value y_k and weight rho_k at time h_k
     run_time h t0 k == the time t_k after k steps
     run_valid p y0 rho h n == the first n steps are valid: 0 < h_k <= rho_k / (16 M_k)

   Main results:
     run_solution : a solution of the ODE on [t_0, t_n] with value y_k at t_k for all k
*)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers mpolynomial normedspace derivative.
Require Import powerseries odesolution polyode polystep.

(** * One step *)
Section Trajectory.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma opp_le0 r : 0 <= r -> - r <= 0.
Proof.
  intros Hr. setoid_replace (- r) with (0 - r) by ring. setoid_replace (0 : R) with (r - r) at 2 by ring.
  apply le_plus_compat. auto.
Qed.

Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

Definition step_solution rho `{!QPos rho} t0 y0 s : E^(S d) := local_solution d p y0 rho (s - t0).

Lemma step_solution_start rho `{!QPos rho} t0 y0 : step_solution rho t0 y0 t0 == y0.
Proof.
  unfold step_solution, local_solution. rewrite (sol_proper d p y0 rho _ 0) by ring. rewrite sol_zero. change (y0 + 0 == y0). apply add0.
Qed.

Lemma step_solution_ode rho `{!QPos rho} t0 y0 :
  ode_solution (poly_field p) (t0 - max_step d p y0 rho) (t0 + max_step d p y0 rho) (step_solution rho t0 y0).
Proof. exact (is_derivative_shift _ _ t0 _ (local_solution_correct_real d p y0 rho)). Qed.

Lemma step_solution_deriv rho `{!QPos rho} t0 y0 i : (i <= d)%nat ->
  is_derivative (fun s => (step_solution rho t0 y0 s)\_i) (fun s => (p\_i).[step_solution rho t0 y0 s])
             (t0 - max_step d p y0 rho) (t0 + max_step d p y0 rho).
Proof. intros Hi. exact (fst (ode_solution_components p _ _ _) (step_solution_ode rho t0 y0) i Hi). Qed.

Lemma step_solution_deriv_step rho `{!QPos rho} t0 y0 i : (i <= d)%nat ->
  is_derivative (fun s => (step_solution rho t0 y0 s)\_i) (fun s => (p\_i).[step_solution rho t0 y0 s])
             t0 (t0 + max_step d p y0 rho).
Proof.
  intros Hi. refine (is_derivative_restrict _ _ _ _ _ _ _ (le_refl _) (step_solution_deriv rho t0 y0 i Hi)).
  setoid_replace (t0 - max_step d p y0 rho) with (t0 + - max_step d p y0 rho) by ring. setoid_replace t0 with (t0 + 0) at 2 by ring.
  apply le_le_plus_le; [apply le_refl|]. apply opp_le0, (max_step_nonneg d p y0 rho).
Qed.

End Trajectory.

(** * Runs *)
Section Run.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing3: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {d : nat} (p : (@mpoly E (S d))^(S d)) (y0 : E^(S d)).

Section Points.
Variables (rho : nat -> Q) (h : nat -> Q).
Context {rho_pos : forall k, QPos (rho k)}.

Fixpoint exact_run k : E^(S d) :=
  match k with
  | O => y0
  | S k => local_solution d p (exact_run k) (rho k) (inject_Q (h k))
  end.

Fixpoint run_time (t0 : R) k : R :=
  match k with
  | O => t0
  | S k => run_time t0 k + inject_Q (h k)
  end.

Definition run_valid n : Prop :=
  forall k, (k < n)%nat -> (0 < h k)%Q /\ inject_Q (h k) <= max_step d p (exact_run k) (rho k).

Lemma run_time_le n t0 : run_valid n -> forall m, (m <= n)%nat -> forall k, (k <= m)%nat -> run_time t0 k <= run_time t0 m.
Proof.
  intros V. induction m; intros M k K; [replace k with 0%nat by lia; apply le_refl|].
  destruct (Nat.eq_dec k (S m)) as [->|Ne]; [apply le_refl|]. apply (le_trans _ _ _ (IHm ltac:(lia) k ltac:(lia))).
  cbn [run_time]. rewrite <- (add0 (run_time t0 m)) at 1.
  apply le_le_plus_le; [apply le_refl|apply inject_Q_nonneg, Qlt_le_weak, V; lia].
Qed.

Theorem run_solution n t0 :
  (0 < n)%nat ->
  run_valid n ->
  { y : R -> E^(S d) & ode_solution (poly_field p) t0 (run_time t0 n) y * (forall k, (k <= n)%nat -> y (run_time t0 k) == exact_run k) }.
Proof.
  intros N V. apply (ode_glue_steps (poly_field p) (poly_field_proper p) (run_time t0) exact_run n N);
    intros k K; destruct (V k K) as [Hp Hm]; cbn [run_time]; set (s := run_time t0 k).
  - apply (gap_lt _ _ (h k) Hp). setoid_replace (s + inject_Q (h k) - s) with (inject_Q (h k) : R) by ring. apply le_refl.
  - exists (step_solution d p (rho k) s (exact_run k)). split; [|split; [apply step_solution_start|]].
    + apply ode_solution_components. intros i Hi.
      apply (is_derivative_restrict _ _ s (s + max_step d p (exact_run k) (rho k))); [apply le_refl| |apply step_solution_deriv_step, Hi].
      apply le_le_plus_le; [apply le_refl|exact Hm].
    + unfold step_solution, local_solution. cbn [exact_run]. unfold local_solution.
      rewrite (sol_proper d p (exact_run k) (rho k) (s + inject_Q (h k) - s) (inject_Q (h k))) by ring. reflexivity.
Qed.
End Points.

Lemma exact_run_ext (j j' : nat -> nat) (h h' : nat -> Q) n : (forall k, (k < n)%nat -> j k = j' k /\ h k = h' k) ->
  exact_run (fun k => qpow 2 (j k)) h n = exact_run (fun k => qpow 2 (j' k)) h' n.
Proof.
  induction n as [|n IH]; intros Eq; [reflexivity|]. cbn [exact_run].
  destruct (Eq n ltac:(lia)) as [-> ->]. rewrite IH by (intros k K; apply Eq; lia). reflexivity.
Qed.
End Run.
