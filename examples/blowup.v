(* Blow-up times from below.  The solution tan of y' = 1 + y^2, y(0) = 0 exists on
   [0, 1.57], so its blow-up time pi/2 (about 1.570796) is larger than 1.57.
   The solution of y' = t^2 + y^2, y(0) = 0 exists on [0, 2], so its blow-up time
   (about 2.00315) is larger than 2.  As an autonomous system: x0' = 1, x1' = x0^2 + x1^2,
   x(0) = (0, 0), so x0(t) = t and x1 = y.  Each proof is one run of the ball solver that
   reaches the time, checked by vm_compute (reaches_spec), and trajectory_correct.  The
   solutions are functions of the ball reals BR. *)
From Stdlib Require Import ZArith QArith List Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import brealcr algebra archimedean tuple polynomial polyivp coqreals ball breal qr ballsolver ballreal.
Require Import derivative odesolution odecorrect.
Import ListNotations.

Open Scope poly_scope.
Definition tan_ivp : APIVP (C := Qr) := {| ivp_rhs := t(QrConst 1%Q + vx * vx); ivp_y0 := t(0%Q) |}.
Definition tan_F := Eval vm_compute in Fis (prepare tan_ivp 12).
Definition tan_data := checked_data tan_F tan_ivp 12.
Definition blow_ivp : APIVP (C := Qr) := {| ivp_rhs := t(QrConst 1%Q; vx * vx + vy * vy); ivp_y0 := t(0%Q; 0%Q) |}.
Definition blow_F := Eval vm_compute in Fis (prepare blow_ivp 12).
Definition blow_data := checked_data blow_F blow_ivp 12.
Close Scope poly_scope.

(* the runs, with at most 5000 steps and precision at most 28 bits, take at least one
   step and reach time 2 and 1.57; the statements repeat the runs literally, so that they
   match trajectory_correct without unfolding *)
Lemma blow_reaches : (0 < length (snd (choose_steps blow_data (2 # 1) 5000 28)))%nat /\
  (2 # 1 <= time (snd (choose_steps blow_data (2 # 1) 5000 28)))%Q.
Proof. apply reaches_spec. vm_compute. reflexivity. Qed.

Lemma tan_reaches : (0 < length (snd (choose_steps tan_data (157 # 100) 5000 28)))%nat /\
  (157 # 100 <= time (snd (choose_steps tan_data (157 # 100) 5000 28)))%Q.
Proof. apply reaches_spec. vm_compute. reflexivity. Qed.

Section Blowup.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring BRRing: (ComRingTheory (A := BR)).
Local Open Scope algebra_scope.

Lemma blow_rhs_1 (x : BR^2) : (tuple_nth 1 (@pA 1 blow_ivp) 0).[x] == tuple_nth 0 x 0 * tuple_nth 0 x 0 + tuple_nth 1 x 0 * tuple_nth 1 x 0.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 1 (ivp_rhs blow_ivp) (PVar 0)) with ((vx * vx + vy * vy)%poly : PolyExpr Qr). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite mpoly_add_spec, !mpoly_mul_spec, !poly_comp1_eval. reflexivity.
Qed.

Lemma blow_rhs_0 (x : BR^2) : (tuple_nth 0 (@pA 1 blow_ivp) 0).[x] == 1.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 0 (ivp_rhs blow_ivp) (PVar 0)) with (QrConst 1%Q). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite const_to_mpoly_eval. apply Q1.
Qed.

Lemma tan_rhs (x : BR^1) : (tuple_nth 0 (@pA 0 tan_ivp) 0).[x] == 1 + tuple_nth 0 x 0 * tuple_nth 0 x 0.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 0 (ivp_rhs tan_ivp) (PVar 0)) with ((QrConst 1%Q + vx * vx)%poly : PolyExpr Qr). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite mpoly_add_spec, mpoly_mul_spec, const_to_mpoly_eval, !poly_comp1_eval. try rewrite Q1. reflexivity.
Qed.

(* y' = 1 + y^2, y(0) = 0 has a solution on [0, 1.57] *)
Theorem tan_blowup_after_157 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157 # 100)) y }.
Proof.
  destruct tan_reaches as [L T].
  destruct (trajectory_correct tan_data (157 # 100) 5000 28 L) as [x [[[X _] _] _]].
  apply (ivp_solution_change _ (fun x => t(1 + x\_0 * x\_0)) _ _ 0 _ (inject_Q (157 # 100))) in X.
  2: { intros z. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. destruct i as [|i]; [|lia].
       rewrite poly_field_nth by lia. apply tan_rhs. }
  2: { apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite (y0A_rational tan_data eq_refl) by lia.
       destruct i as [|i]; [|lia]. apply Q0. }
  2: { apply archimedean.Qle, T. }
  exists (fun t => (x t)\_0). destruct X as [X0 DX]. split.
  - exact (tuple_nth_ext2 _ _ 0 0 X0 0 ltac:(lia)).
  - exact (fst (is_derivative_components _ _ _ _) DX 0%nat ltac:(lia)).
Qed.

(* x0' = 1, x1' = x0^2 + x1^2, x(0) = (0, 0) has a solution on [0, 2]; x0(t) = t and x1 is
   the solution of y' = t^2 + y^2, y(0) = 0 *)
Theorem blowup_after_2 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2 # 1)) x }.
Proof.
  destruct blow_reaches as [L T].
  destruct (trajectory_correct blow_data (2 # 1) 5000 28 L) as [x [[[X _] _] _]].
  exists x. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ X).
  - intros z. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite poly_field_nth by lia.
    destruct i as [|[|i]]; [apply blow_rhs_0|apply blow_rhs_1|lia].
  - apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite (y0A_rational blow_data eq_refl) by lia.
    destruct i as [|[|i]]; [apply Q0|apply Q0|lia].
  - apply archimedean.Qle, T.
Qed.
End Blowup.
Print Assumptions tan_blowup_after_157.
Print Assumptions blowup_after_2.
