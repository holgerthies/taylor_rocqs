(* Lower bounds on blow-up times.  If a run of the ball solver reaches T, then the solution
   exists on [0, T] (trajectory_correct), so its blow-up time is larger than T.  Here this is
   instantiated for y' = 1 + y^2, y(0) = 0, with solution tan t and blow-up at pi/2, and for
   y' = t^2 + y^2, y(0) = 0, as the autonomous system x0' = 1, x1' = x0^2 + x1^2, with
   blow-up at about 2.00315.  The solutions are functions of the ball reals BR.
   examples/blowup.v proves bounds for concrete T. *)
From Stdlib Require Import ZArith QArith List Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polynomial polyivp ball breal ballsolver ballreal testsystems.
Require Import derivative odesolution odecorrect.
Import ListNotations.

Definition ric_data := prepare (E := BR) ric_ivp 20.
Definition blow_data := prepare (E := BR) blow_ivp 20.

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

Lemma ric_rhs (x : BR^1) : (tuple_nth 0 (@pA 0 ric_ivp) 0).[x] == 1 + tuple_nth 0 x 0 * tuple_nth 0 x 0.
Proof.
  unfold pA, pE, vecp. rewrite (tuple_map_nth _ _ _ _ (PVar 0)) by lia.
  change (tuple_nth 0 (ivp_rhs ric_ivp) (PVar 0)) with ((QrConst 1%Q + vx * vx)%poly : PolyExpr Qr). cbv [QrConst toQr]. cbn [make_poly PolyExpr_rect]. cbv [c_val real_coeff_val qr].
  rewrite mpoly_add_spec, mpoly_mul_spec, const_to_mpoly_eval, !poly_comp1_eval. try rewrite Q1. reflexivity.
Qed.

(* y' = 1 + y^2, y(0) = 0 has a solution on [0, T] if the run reaches T *)
Theorem ric_exists (T : Q) k wmax : reaches T (snd (choose_steps ric_data T k wmax)) = true ->
  { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q T) y }.
Proof.
  intros [L HT]%reaches_spec.
  destruct (trajectory_correct ric_data T k wmax L) as [x [[[X _] _] _]].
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

(* x0' = 1, x1' = x0^2 + x1^2, x(0) = (0, 0) has a solution on [0, T] if the run reaches T;
   x0(t) = t and x1 is the solution of y' = t^2 + y^2, y(0) = 0 *)
Theorem blow_exists (T : Q) k wmax : reaches T (snd (choose_steps blow_data T k wmax)) = true ->
  { x : BR -> BR^2 & ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q T) x }.
Proof.
  intros [L HT]%reaches_spec.
  destruct (trajectory_correct blow_data T k wmax L) as [x [[[X _] _] _]].
  exists x. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ X).
  - intros z. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite poly_field_nth by lia.
    destruct i as [|[|i]]; [apply blow_rhs_0|apply blow_rhs_1|lia].
  - apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite (start_rational blow_data eq_refl) by lia.
    destruct i as [|[|i]]; [apply Q0|apply Q0|lia].
  - apply archimedean.Qle, HT.
Qed.
End Blowup.
