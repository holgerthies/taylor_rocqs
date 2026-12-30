(*
   A solution in complex time

   The solution 1 / sqrt (1 - 2 t) of y' = y^3, y(0) = 1 cannot be continued to t = 1 along
   the real line, as it is singular at t = 1/2. In the complex plane it can be continued
   around the singularity, and the value at t = 1 depends on the path:

   Main results:
     cubic_upper : y(1) is within 2^-16 of i for the continuation along the path from 0 over (1 + i) / 2 to 1
     cubic_lower : y(1) is within 2^-16 of -i for the continuation along the path from 0 over (1 - i) / 2 to 1
*)
From Stdlib Require Import ZArith QArith List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polyivp normedspace complex derivative odesolution polyode transfer coefficients complex_solver.
Require Import ball ballsolver complexball ballstep complextime.
Import ListNotations.

(* y' = y^3, y(0) = 1 *)
Definition cubic_ivp : APIVP (C := GQ) := {| ivp_rhs := t(vx * vx * vx)%poly; ivp_y0 := t(mkGQ 1 0) |}.

(* the steps of the two paths from 0 to 1, over (1 + i) / 2 and over (1 - i) / 2 *)
Definition upper_path : list GQ := [mkGQ (1#2) (1#2); mkGQ (1#2) (-1#2)].
Definition lower_path : list GQ := [mkGQ (1#2) (-1#2); mkGQ (1#2) (1#2)].

Definition cubic_start : tuple 1 cball := t(c_ball 42 (mkGQ 1 0) 1).

(* the ball at t = 1, after 256 steps on each of the two segments *)
Lemma upper_run : path_run 42 13 8 (ivp_rhs cubic_ivp) upper_path cubic_start = Some t(CB 76 4398046511106 57025929).
Proof. native_cast_no_check (eq_refl (Some t(CB 76 4398046511106 57025929))). Time Qed.

Lemma lower_run : path_run 42 13 8 (ivp_rhs cubic_ivp) lower_path cubic_start = Some t(CB 1 (-4398046511035) 57025929).
Proof. native_cast_no_check (eq_refl (Some t(CB 1 (-4398046511035) 57025929))). Time Qed.

Section Cubic.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing : (ComRingTheory (A := CRcarrier CR)).
Local Notation C := (@cx CR).
Local Open Scope algebra_scope.

(* y is any solution of y' = y^3, y(0) = 1 on a domain D of complex times *)
Variables (D : C -> Prop) (D_proper : Proper (equiv ==> iff) D) (y : C -> tuple 1 C).
Hypothesis (Dy : ode_solution_on D (poly_field (pE (E := C) 0 (ivp_rhs cubic_ivp))) y).
Hypothesis (y0 : y 0 == t(1)).

Lemma cubic_start_in : y 0 ∈[42] cubic_start.
Proof.
  intros i Hi a b. assert (i = 0)%nat as -> by lia.
  apply (inbE_proper 42 (vscale (inject_Q (1 # 1)) (c_val (mkGQ 1 0)))); [|apply c_ball_inb; discriminate].
  rewrite (tuple_nth_proper 0 _ _ y0 a a (reflexivity a)). simpl. split; simpl; rewrite ?Q0, ?Q1; ring.
Qed.

Lemma cubic_end os b (z : GQ) :
  on_path D 0 os -> path_end (0 : C) os == 1 -> D (path_end 0 os) -> path_run 42 13 8 (ivp_rhs cubic_ivp) os cubic_start = Some t(b) ->
  (Qabs.Qabs ((cr b # 2 ^ 42) - gre z) + Qabs.Qabs ((ci b # 2 ^ 42) - gim z) + (ce b # 2 ^ 42) <= 1 # 2 ^ 16)%Q ->
  `|(y 1)\_0 - c_val z| <= inject_Q (1 # 2 ^ 16).
Proof.
  intros P E De Hr Hb.
  pose proof (path_correct 0 _ D D_proper y Dy 42 13 8 os ltac:(discriminate) ltac:(discriminate) 0 cubic_start _ P cubic_start_in Hr) as X.
  destruct (X 0%nat ltac:(lia) 0 (bt_zero 42)) as [_ B].
  change (tuple_nth 0 t(b) (bt_zero 42)) with b in B.
  assert (Ey : y (path_end 0 os) == y 1) by (apply (deriv_proper_on _ _ _ Dy); [exact De|apply (D_proper _ _ E), De|exact E]).
  rewrite <- (tuple_nth_proper 0 _ _ Ey 0 0 (reflexivity _)).
  set (y1 := tuple_nth 0 (y (path_end 0 os)) 0) in *.
  refine (le_trans _ _ _ (norm_vsub_triangle (CR := CR) (E := C) y1 (ccenter 42 b) (c_val z)) _).
  assert (Nc : `|vsub (ccenter 42 b) (c_val z)| ==
    inject_Q (Qabs.Qabs ((cr b # 2 ^ 42) - gre z) + Qabs.Qabs ((ci b # 2 ^ 42) - gim z))%Q).
  { rewrite archimedean.Qplus, <- !abs_inject_Q, !inject_Q_minus. reflexivity. }
  rewrite Nc. apply (le_trans _ (inject_Q (ce b # 2 ^ 42) + inject_Q (Qabs.Qabs ((cr b # 2 ^ 42) - gre z) + Qabs.Qabs ((ci b # 2 ^ 42) - gim z))%Q)).
  - apply le_le_plus_le; [exact B|apply le_refl].
  - rewrite <- archimedean.Qplus. apply archimedean.Qle. rewrite QArith_base.Qplus_comm. exact Hb.
Qed.

Lemma end_in_path os : forall t0 : C, on_path D t0 os -> D (path_end t0 os).
Proof. induction os as [|o os IH]; intros t0 P; [exact P|apply IH, P]. Qed.

Theorem cubic_upper : on_path D 0 upper_path -> `|(y 1)\_0 - c_val (mkGQ 0 1)| <= inject_Q (1 # 2 ^ 16).
Proof.
  intros P. apply (cubic_end upper_path (CB 76 4398046511106 57025929) (mkGQ 0 1) P); [|apply end_in_path, P|exact upper_run|vm_compute; discriminate].
  split; simpl; rewrite <- ?Q0, <- ?Q1, <- ?archimedean.Qplus; apply injectQ_proper; reflexivity.
Qed.

Theorem cubic_lower : on_path D 0 lower_path -> `|(y 1)\_0 - c_val (mkGQ 0 (-1))| <= inject_Q (1 # 2 ^ 16).
Proof.
  intros P. apply (cubic_end lower_path (CB 1 (-4398046511035) 57025929) (mkGQ 0 (-1)) P); [|apply end_in_path, P|exact lower_run|vm_compute; discriminate].
  split; simpl; rewrite <- ?Q0, <- ?Q1, <- ?archimedean.Qplus; apply injectQ_proper; reflexivity.
Qed.
End Cubic.
Print Assumptions cubic_upper.
