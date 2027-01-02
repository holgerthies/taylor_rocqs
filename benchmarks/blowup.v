(* Lower bounds on the blow-up times: the solution exists on [0, T]. *)
From Stdlib Require Import ZArith QArith List Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polynomial mpolynomial polyivp coefficients ball ballreals ballsolver real_solver.
Require Import derivative odesolution polyode correctness existence testsystems.
Import ListNotations.

#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

Definition ric_data := prepare (E := BR) ric_ivp.
Definition blow_data := prepare (E := BR) blow_ivp.

Section Blowup.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.
Add Ring BRRing: (ComRingTheory (A := BR)).

Lemma blow_rhs_1 (x : BR^2) : ((@pA 1 blow_ivp)\_1).[x] == x\_0 * x\_0 + x\_1 * x\_1.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 1 (ivp_rhs blow_ivp) (PVar 0)) with ((vx * vx + vy * vy)%poly : PolyExpr Qr). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite mpoly_add_spec, !mpoly_mul_spec, !poly_comp1_eval. reflexivity.
Qed.

Lemma blow_rhs_0 (x : BR^2) : ((@pA 1 blow_ivp)\_0).[x] == 1.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 0 (ivp_rhs blow_ivp) (PVar 0)) with (QrConst 1%Q). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite const_to_mpoly_eval. apply Q1.
Qed.

Lemma ric_rhs (x : BR^1) : ((@pA 0 ric_ivp)\_0).[x] == 1 + x\_0 * x\_0.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 0 (ivp_rhs ric_ivp) (PVar 0)) with ((QrConst 1%Q + vx * vx)%poly : PolyExpr Qr). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite mpoly_add_spec, mpoly_mul_spec, const_to_mpoly_eval, !poly_comp1_eval. try rewrite Q1. reflexivity.
Qed.

Lemma ric_exists (T : Q) Nmax k wmax : reaches T (snd (choose_steps (Bt := Bt) ric_data T Nmax k wmax)) = true ->
  { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q T) y }.
Proof.
  intros [L HT]%reaches_spec.
  destruct (trajectory_correct (Bt := Bt) ric_data T Nmax k wmax L) as [x [[[X _] _] _]].
  apply (ivp_solution_change _ (fun x => t(1 + x\_0 * x\_0)) _ _ 0 _ (inject_Q T)) in X.
  2: { intros z. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. destruct i as [|i]; [|lia].
       rewrite poly_field_nth by lia. apply ric_rhs. }
  2: { apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite (start_rational ric_data eq_refl) by lia.
       destruct i as [|i]; [|lia]. apply Q0. }
  2: { apply archimedean.Qle, HT. }
  exists (fun t => (x t)\_0). destruct X as [X0 DX]. split.
  - exact (tuple_nth_ext2 _ _ 0 0 X0 0 ltac:(lia)).
  - exact (fst (is_derivative_components _ _ _ _) DX 0%nat ltac:(lia)).
Qed.

Lemma blow_exists (T : Q) Nmax k wmax : reaches T (snd (choose_steps (Bt := Bt) blow_data T Nmax k wmax)) = true ->
  { x : BR -> BR^2 & ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q T) x }.
Proof.
  intros [L HT]%reaches_spec.
  destruct (trajectory_correct (Bt := Bt) blow_data T Nmax k wmax L) as [x [[[X _] _] _]].
  exists x. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ X).
  - intros z. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite poly_field_nth by lia.
    destruct i as [|[|i]]; [apply blow_rhs_0|apply blow_rhs_1|lia].
  - apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite (start_rational blow_data eq_refl) by lia.
    destruct i as [|[|i]]; [apply Q0|apply Q0|lia].
  - apply archimedean.Qle, HT.
Qed.
End Blowup.

(* y' = 1 + y^2, y(0) = 0, with blow-up at pi/2 = 1.570796... *)
Theorem ric_blowup_after_1_5 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (3 # 2)) y }.
Proof. apply (ric_exists (3 # 2) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_57 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157 # 100)) y }.
Proof. apply (ric_exists (157 # 100) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_5707 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (15707 # 10000)) y }.
Proof. apply (ric_exists (15707 # 10000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_57079 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157079 # 100000)) y }.
Proof. apply (ric_exists (157079 # 100000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* y' = t^2 + y^2, y(0) = 0, as x0' = 1, x1' = x0^2 + x1^2, with blow-up at 2.003147... *)
Theorem blowup_after_1_9 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (19 # 10)) x }.
Proof. apply (blow_exists (19 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2 # 1)) x }.
Proof. apply (blow_exists (2 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2_002 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2002 # 1000)) x }.
Proof. apply (blow_exists (2002 # 1000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2_003 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2003 # 1000)) x }.
Proof. apply (blow_exists (2003 # 1000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* the other systems are defined in testsystems.v *)

(* blow-up at 1.181387... *)
Theorem coop_blowup_after_1_1 : { y & is_solution (prepare (E := BR) coop_ivp) (11 # 10) y }.
Proof. apply (run_solution _ (11 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 2.615571... *)
Theorem painleve_blowup_after_2 : { y & is_solution (prepare (E := BR) painleve_ivp) (2 # 1) y }.
Proof. apply (run_solution _ (2 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem painleve_blowup_after_2_3 : { y & is_solution (prepare (E := BR) painleve_ivp) (23 # 10) y }.
Proof. apply (run_solution _ (23 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem painleve_blowup_after_2_4 : { y & is_solution (prepare (E := BR) painleve_ivp) (24 # 10) y }.
Proof. apply (run_solution _ (24 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem painleve_blowup_after_2_5 : { y & is_solution (prepare (E := BR) painleve_ivp) (25 # 10) y }.
Proof. apply (run_solution _ (25 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 0.508644... *)
Theorem waves_blowup_after_0_5 : { y & is_solution (prepare (E := BR) waves_ivp) (1 # 2) y }.
Proof. apply (run_solution _ (1 # 2) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* collision at pi / sqrt 8 = 1.110720... *)
Theorem collision_after_1 : { y & is_solution (prepare (E := BR) collision_ivp) (1 # 1) y }.
Proof. apply (run_solution _ (1 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem collision_after_1_1 : { y & is_solution (prepare (E := BR) collision_ivp) (11 # 10) y }.
Proof. apply (run_solution _ (11 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem collision_after_1_11 : { y & is_solution (prepare (E := BR) collision_ivp) (111 # 100) y }.
Proof. apply (run_solution _ (111 # 100) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem collision_after_1_1107 : { y & is_solution (prepare (E := BR) collision_ivp) (11107 # 10000) y }.
Proof. apply (run_solution _ (11107 # 10000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 1.730108... *)
Theorem vdpback_blowup_after_1_5 : { y & is_solution (prepare (E := BR) vdpback_ivp) (3 # 2) y }.
Proof. apply (run_solution _ (3 # 2) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 1.077386... *)
Theorem heatblow_blowup_after_1 : { y & is_solution (prepare (E := BR) heatblow_ivp) (1 # 1) y }.
Proof. apply (run_solution _ (1 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem heatblow_blowup_after_1_07 : { y & is_solution (prepare (E := BR) heatblow_ivp) (107 # 100) y }.
Proof. apply (run_solution _ (107 # 100) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem heatblow_blowup_after_1_077 : { y & is_solution (prepare (E := BR) heatblow_ivp) (1077 # 1000) y }.
Proof. apply (run_solution _ (1077 # 1000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem heatblow_blowup_after_1_0773 : { y & is_solution (prepare (E := BR) heatblow_ivp) (10773 # 10000) y }.
Proof. apply (run_solution _ (10773 # 10000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Print Assumptions ric_blowup_after_1_57079.
Print Assumptions blowup_after_2_003.
Print Assumptions painleve_blowup_after_2.
