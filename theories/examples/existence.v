(*
   Lower bounds on blow-up times

   If a run of the solver reaches T, then the solution exists on [0, T]. See
   examples/blowup.v for concrete T.

   Main results:
     ric_exists : a solution of y' = 1 + y^2, y(0) = 0 exists on [0, T] if the run
         reaches T; the solution is tan t
     blow_exists : the same for y' = t^2 + y^2, y(0) = 0, as the system x0' = 1, x1' =
         x0^2 + x1^2
     is_solution D T y == y solves the problem D on [0, T]
     run_solution : there is a solution on [0, T] if the run reaches T; the tactic
         exists_by_run Nmax k wmax proves this for a given problem and T
*)
From Stdlib Require Import ZArith QArith List Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polynomial mpolynomial polyivp coefficients ball ballreals ballsolver real_solver testsystems.
Require Import derivative odesolution polyode correctness.
Import ListNotations.

Definition ric_data := prepare (E := BR) ric_ivp.
Definition blow_data := prepare (E := BR) blow_ivp.

Section Blowup.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.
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

Theorem ric_exists (T : Q) Nmax k wmax : reaches T (snd (choose_steps (Bt := Bt) ric_data T Nmax k wmax)) = true ->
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

Theorem blow_exists (T : Q) Nmax k wmax : reaches T (snd (choose_steps (Bt := Bt) blow_data T Nmax k wmax)) = true ->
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

(** * Any real problem *)
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

Definition is_solution {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (T : Q) (y : BR -> BR^(S d)) : Type :=
  ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q T) y.

Section Run.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.

Theorem run_solution {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (T : Q) Nmax k wmax :
  reaches T (snd (choose_steps (Bt := Bt) D T Nmax k wmax)) = true -> { y & is_solution D T y }.
Proof.
  intros [L HT]%reaches_spec. destruct (trajectory_correct (Bt := Bt) D T Nmax k wmax L) as [y [[[X _] _] _]].
  exists y. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ X); try reflexivity. apply archimedean.Qle, HT.
Qed.
End Run.

(* a run with orders at most Nmax, at most k steps and precision at most wmax, computed when Qed checks the proof *)
Tactic Notation "exists_by_run" constr(Nmax) constr(k) constr(wmax) := apply (run_solution _ _ Nmax k wmax); native_cast_no_check (eq_refl true).
