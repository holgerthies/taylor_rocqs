(* The solution of one step from (t_k, y_k):  step_solution t_k y_k s = y_k + sol(s - t_k)
   (taylorcoefficients.v), a function to R^(d+1).  It starts at y_k and solves the ODE on
   [t_k - r_k, t_k + r_k],
   r_k = rad p y_k k (odederivative.v) for the weight exponent k of the step. *)
From Stdlib Require Import QArith ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial polyivp.
Require Import normedspace derivative odesolution psderivative odederivative taylorcoefficients formalsolution.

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
  intros D eps He. destruct (D eps He) as [del [Hd ms]]. exists del. split; [exact Hd|].
  intros x y [X0 X1] [Y0 Y1] Hxy.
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

Variables (d : nat) (p : (@mpoly R (S d))^(S d)).

(* kw is the weight exponent of the coefficient bound of the step *)
Lemma sol_proper y0 kw t1 t2 : t1 == t2 -> sol d p y0 kw t1 == sol d p y0 kw t2.
Proof. intros E. unfold sol. apply solution_proper, sclamp_proper, E. Qed.

Lemma sol_zero y0 kw : sol d p y0 kw 0 == 0.
Proof.
  apply (tuple_nth_ext' _ _ 0 0). intros j Hj. rewrite vec0_nth. apply eq_close. intros eps He.
  assert (I0 : in_interval (- rad d p y0 kw) (rad d p y0 kw) 0).
  { pose proof (rad_nonneg d p y0 kw). split; [apply opp_le0|]; auto. }
  destruct (sol_converges_nth d p y0 kw j 0 Hj I0 eps He) as [N HN]. specialize (HN N (Nat.le_refl _)).
  assert (Z : ps_sum (coeff d p y0 j) 0 N == 0).
  { assert (G1 : forall u : R, u * 0 == 0) by (intros; ring).
    assert (G2 : forall u v : R, u * (0 * v) == 0) by (intros; ring).
    unfold ps_sum. apply sum_zero. intros [|m] _; simpl npow.
    - rewrite mul1, coeff_tau. unfold tau, taylor_map, eval_at. simpl Nat.iter. rewrite poly_comp1_eval, vec0_nth. apply G1.
    - apply G2. }
  rewrite Z in HN. exact HN.
Qed.

(* the solution of the step from (t0, y0) *)
Definition step_solution kw t0 y0 s : R^(S d) := Ysol d p y0 kw (s - t0).

Lemma step_solution_start kw t0 y0 : step_solution kw t0 y0 t0 == y0.
Proof.
  unfold step_solution, Ysol. rewrite (sol_proper y0 kw _ 0) by ring. rewrite sol_zero. change (y0 + 0 == y0). apply add0.
Qed.

Lemma step_solution_ode kw t0 y0 :
  ode_solution (poly_field p) (t0 - rad d p y0 kw) (t0 + rad d p y0 kw) (step_solution kw t0 y0).
Proof. exact (is_derivative_shift _ _ t0 _ (solution_is_ode d p y0 kw)). Qed.

Lemma step_solution_deriv kw t0 y0 i : (i <= d)%nat ->
  is_derivative_real (fun s => tuple_nth i (step_solution kw t0 y0 s) 0) (fun s => (tuple_nth i p 0).[step_solution kw t0 y0 s])
             (t0 - rad d p y0 kw) (t0 + rad d p y0 kw).
Proof. intros Hi. exact (proj1 (poly_solution p _ _ _) (step_solution_ode kw t0 y0) i Hi). Qed.

(* on the step itself, [t0, t0 + r] *)
Lemma step_solution_deriv_step kw t0 y0 i : (i <= d)%nat ->
  is_derivative_real (fun s => tuple_nth i (step_solution kw t0 y0 s) 0) (fun s => (tuple_nth i p 0).[step_solution kw t0 y0 s])
             t0 (t0 + rad d p y0 kw).
Proof.
  intros Hi. refine (deriv_restrict _ _ _ _ _ _ _ (le_refl _) (step_solution_deriv kw t0 y0 i Hi)).
  setoid_replace (t0 - rad d p y0 kw) with (t0 + - rad d p y0 kw) by ring. setoid_replace t0 with (t0 + 0) at 2 by ring.
  apply le_le_plus_le; [apply le_refl|]. apply opp_le0, rad_nonneg.
Qed.

End Trajectory.
