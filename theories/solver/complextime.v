(*
   Solutions along paths in a normed algebra, e.g. in the complex plane

   The time of the solution y of y' = F(y) ranges over a normed algebra E. On the line
   segment from t0 to t0 + o, the function r |-> y(t0 + r o) of a real time r in [0, 1]
   solves z' = o F(z), so the solver for real time can follow y along paths that consist
   of line segments.

   Definitions:
     line t0 o r == the point t0 + r o
     scale_rhs o rhs == the right-hand side o * rhs
     on_path D t0 os == the path from t0 with the segments os lies in the domain D
     path_end t0 os == the end of this path
     segment_run w N s rhs a == 2^s steps of size 2^-s for y' = rhs(y)
     path_run w N s rhs os a == the balls at the end of the path with the segments os,
         starting from the balls a, with steps of size 2^-s and order N at precision w

   Main results:
     is_derivative_line : the derivative along a line segment
     path_correct : if y solves y' = F(y) on a domain that contains the path, then the
         balls computed by path_run enclose the value of y at the end of the path
*)
From Stdlib Require Import ZArith QArith List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers polynomial polyivp transfer normedspace derivative odesolution.
Require Import ball ballstep ballsolver odecorrect.
Import ListNotations.

Definition scale_rhs {C d} (o : C) (rhs : tuple d (PolyExpr C)) : tuple d (PolyExpr C) := tuple_map (PMul (PConst o)) rhs.

Section Run.
Context {C : Type} `{RawRingWithOpp (A := C)} {Bt : Type} `{CB : CoeffBall C Bt} `{BO : BallOps Bt}.
#[local] Existing Instance bt_setoid.

Definition segment_run {d} w N s (rhs : (PolyExpr C)^(S d)) (a : Bt^(S d)) : option (Bt^(S d)) :=
  run w (ball_rhs w d rhs) (ball_Fis w d (taylor_lists (vecp (fun c : C => c) (S d) rhs) N))
    (const_order N (repeat s (2 ^ Z.to_nat s))) a.

Fixpoint path_run {d} w N s (rhs : (PolyExpr C)^(S d)) (os : list C) (a : Bt^(S d)) : option (Bt^(S d)) :=
  match os with
  | [] => Some a
  | o :: os' => match segment_run w N s (scale_rhs o rhs) a with Some a' => path_run w N s rhs os' a' | None => None end
  end.
End Run.

Section Line.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing : (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {A : Type} `{NormedAlgebra (CR := CR) A}.

Definition line (t0 o : A) (r : R) : A := vadd t0 (vscale r o).

Lemma line_sub t0 o r r' : vsub (line t0 o r') (line t0 o r) == vscale (r' - r) o.
Proof.
  unfold line. rewrite vsub_vadd. rewrite vsub_diag, vadd0_l. unfold vsub. rewrite vopp_scale, <- vscale_mul.
  rewrite <- vscale_addl. apply vscale_proper; [ring|reflexivity].
Qed.

#[global] Instance line_proper t0 o : Proper (equiv ==> equiv) (line t0 o).
Proof. intros r r' Er. unfold line. apply vadd_proper; [reflexivity|]. apply vscale_proper; [exact Er|reflexivity]. Qed.

Lemma is_derivative_line {E} `{NormedSpace (CR := CR) E} `{!NormedModule A E} (D : A -> Prop) (f f' : A -> E) t0 o a b :
  is_derivative_on D f f' -> (forall r, in_interval a b r -> D (line t0 o r)) ->
  is_derivative (fun r => f (line t0 o r)) (fun r => act o (f' (line t0 o r))) a b.
Proof.
  intros Df I eps He. set (U := qnat (S (upper `|o|))).
  assert (U0 : (0 < U)%Q) by (unfold U, qnat, Qlt; simpl; lia).
  assert (Uo : `|o| <= inject_Q U).
  { apply (le_trans _ _ _ (upper_spec _)). rewrite ntimes_inject. apply archimedean.Qle.
    unfold U, qnat. rewrite <- Zle_Qle. lia. }
  assert (P : forall q, (0 < q)%Q -> (0 < q / U)%Q) by (intros q Hq; apply Qlt_shift_div_l; [exact U0|rewrite Qmult_0_l; exact Hq]).
  assert (EU : forall q, inject_Q (q / U)%Q * inject_Q U == inject_Q q).
  { intros q. rewrite <- archimedean.Qmult. apply injectQ_proper.
    assert (F : (q / U * U == q)%Q) by (field; intros Z; rewrite Z in U0; discriminate). exact F. }
  destruct (Df _ (P eps He)) as [delta [Hd B]]. exists (delta / U)%Q. split; [apply P, Hd|].
  intros x y X Y Hxy. change (abs (y - x) <= inject_Q (delta / U)%Q) in Hxy.
  assert (N : `|vsub (line t0 o y) (line t0 o x)| <= abs (y - x) * inject_Q U).
  { rewrite line_sub, norm_scale. apply mul_le_compat_pos; [apply abs_nonneg|exact Uo]. }
  assert (Hq : forall q, (0 < q)%Q -> (0 : R) <= inject_Q q) by (intros q Hq; rewrite <- Q0; apply archimedean.Qle, Qlt_le_weak, Hq).
  assert (LE : forall u v : R, u == v -> u <= v) by (intros u v Euv; rewrite Euv; apply le_refl).
  assert (MR : forall u v : R, u <= v -> u * inject_Q U <= v * inject_Q U).
  { intros u v L. rewrite (mulC u), (mulC v). apply mul_le_compat_pos; [apply Hq, U0|exact L]. }
  specialize (B _ _ (I x X) (I y Y)).
  change (`|vsub (vsub (f (line t0 o y)) (f (line t0 o x))) (vscale (y - x) (act o (f' (line t0 o x))))| <= inject_Q eps * abs (y - x)).
  assert (B' := B (le_trans _ _ _ N (le_trans _ _ _ (MR _ _ Hxy) (LE _ _ (EU delta))))).
  rewrite line_sub in B' at 1. rewrite act_vscale_l in B'.
  apply (le_trans _ _ _ B'). apply (le_trans _ _ _ (mul_le_compat_pos (Hq _ (P eps He)) N)).
  apply LE. rewrite <- (EU eps). ring.
Qed.
End Line.

Section Path.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.

Fixpoint on_path (D : E -> Prop) (t0 : E) (os : list C) : Prop :=
  match os with
  | [] => D t0
  | o :: os' => (forall r : R, in_interval 0 1 r -> D (line t0 (c_val o) r)) /\ on_path D (vadd t0 (c_val o)) os'
  end.

Fixpoint path_end (t0 : E) (os : list C) : E :=
  match os with [] => t0 | o :: os' => path_end (vadd t0 (c_val o)) os' end.

Lemma time_repeat s : (0 <= s)%Z -> (time (repeat s (2 ^ Z.to_nat s)) == 1)%Q.
Proof.
  intros S0. unfold time. rewrite Qred_correct.
  assert (G : forall n q, (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s))) (repeat s n) q
    == q + inject_Z (Z.of_nat n) * Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q).
  { induction n as [|n IH]; intros q; cbn [repeat fold_left]; [ring|].
    rewrite IH, Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. ring. }
  rewrite G, Nat2Z.inj_pow, Z2Nat.id, Z.shiftl_1_l by exact S0. change (Z.of_nat 2) with 2%Z.
  pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) S0). unfold Qeq, inject_Z. simpl. rewrite Z2Pos.id by lia. lia.
Qed.

Variables (d : nat) (rhs : tuple (S d) (PolyExpr C)).
Local Notation p := (pE (E := E) d rhs).

Lemma scale_rhs_field o (x : E^(S d)) :
  poly_field (pE (E := E) d (scale_rhs o rhs)) x == act (NormedModule := tuple_module (S d)) (c_val o) (poly_field p x).
Proof.
  apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite poly_field_nth by exact Hi.
  transitivity (c_val o * tuple_nth i (poly_field p x) 0).
  - rewrite poly_field_nth by exact Hi. unfold pE, vecp, scale_rhs.
    rewrite !(tuple_map_nth _ _ _ _ (PVar 0)) by exact Hi. cbn [make_poly PolyExpr_rect].
    rewrite mpoly_mul_spec, const_to_mpoly_eval. reflexivity.
  - change (c_val o * tuple_nth i (poly_field p x) 0 == tuple_nth i (tuple_map (act (NormedModule := algebra_module) (c_val o)) (poly_field p x)) 0).
    rewrite (tuple_map_nth _ _ _ _ 0) by exact Hi. reflexivity.
Qed.

Variables (D : E -> Prop) (D_proper : Proper (equiv ==> iff) D) (y : E -> E^(S d)).
Hypothesis (Dy : ode_solution_on D (poly_field p) y).

Lemma segment_correct w N s o t0 a r : (0 <= w)%Z -> (0 <= s)%Z ->
  (forall r : R, in_interval 0 1 r -> D (line t0 (c_val o) r)) -> trel (inbE w) (y t0) a ->
  segment_run w N s (scale_rhs o rhs) a = Some r -> trel (inbE w) (y (vadd t0 (c_val o))) r.
Proof.
  intros W S0 I Ha Hr. set (ss := repeat s (2 ^ Z.to_nat s)).
  assert (T1 : (inject_Q (time ss) : R) == 1) by (rewrite <- Q1; apply injectQ_proper, time_repeat, S0).
  assert (I0 : in_interval (0 : R) 1 0) by (split; [apply le_refl|rewrite <- Q0, <- Q1; apply archimedean.Qle; discriminate]).
  assert (I1 : in_interval (0 : R) 1 1) by (split; [apply I0|apply le_refl]).
  assert (L0 : line t0 (c_val o) (0 : R) == t0) by (unfold line; rewrite vscale_zero; apply vadd0).
  assert (L1 : line t0 (c_val o) (1 : R) == vadd t0 (c_val o)) by (unfold line; rewrite vscale1; reflexivity).
  pose proof (enclosure_data (CR := CR) (E := E) w W d (scale_rhs o rhs) N) as En.
  assert (Ln : (0 < length (const_order N ss))%nat).
  { unfold const_order, ss. rewrite length_map, repeat_length. pose proof (Nat.pow_nonzero 2 (Z.to_nat s)). lia. }
  destruct (ball_run_correct (CR := CR) d (pE (E := E) d (scale_rhs o rhs)) N w W _ _ En (const_order N ss)
    (const_order_ok _ _ _ (le_n N)) (y t0) a Ha ltac:(unfold segment_run in Hr; fold ss in Hr; rewrite Hr; discriminate) Ln)
    as [Y [[[_ B] _] U]].
  rewrite const_order_snd in *.
  specialize (B (length (const_order N ss)) w _ _ (const_order N ss) a r W En (le_n _) (const_order_ok _ _ _ (le_n N))).
  replace (length (const_order N ss)) with (length ss) in B by (unfold const_order; symmetry; apply length_map).
  rewrite firstn_all in B. specialize (B (const_order_snd _ _) Ha Hr).
  assert (Z1 : y (vadd t0 (c_val o)) == Y (inject_Q (time ss))).
  { transitivity (y (line t0 (c_val o) (inject_Q (time ss)))).
    - apply (deriv_proper_on _ _ _ Dy).
      + apply (D_proper _ _ L1), I, I1.
      + apply (D_proper _ _ (line_proper t0 (c_val o) _ _ T1)), I, I1.
      + rewrite <- L1. symmetry. apply line_proper, T1.
    - apply (U (fun r => y (line t0 (c_val o) r))).
      + split.
        * apply (deriv_proper_on _ _ _ Dy); [|apply (D_proper _ _ L0), I, I0|].
          -- apply (D_proper _ _ (line_proper t0 (c_val o) _ _ Q0)), I, I0.
          -- rewrite <- L0 at 2. apply line_proper, Q0.
        * apply (is_derivative_ext _ _ _ _ _ _ (fun r => reflexivity _) (fun r => symmetry (scale_rhs_field o (y (line t0 (c_val o) r))))).
          apply (is_derivative_line D y (fun t => poly_field p (y t)) t0 (c_val o) _ _ Dy).
          intros q [Q2 Q3]. apply I. split; [rewrite <- Q0; exact Q2|rewrite <- T1; exact Q3].
      + split; [|apply le_refl]. rewrite T1, Q0. apply I0. }
  intros i Hi u v. refine (inbE_proper w _ _ _ _ (B i Hi u v)). apply tuple_nth_proper; [symmetry; exact Z1|reflexivity].
Qed.

Theorem path_correct w N s os : (0 <= w)%Z -> (0 <= s)%Z -> forall t0 a r,
  on_path D t0 os -> trel (inbE w) (y t0) a -> path_run w N s rhs os a = Some r ->
  trel (inbE w) (y (path_end t0 os)) r.
Proof.
  intros W S0. induction os as [|o os IH]; intros t0 a r P Ha Hr; cbn [path_run path_end] in *.
  - injection Hr as <-. exact Ha.
  - destruct P as [P1 P2]. destruct segment_run as [a'|] eqn:Sg; [|discriminate].
    exact (IH _ a' r P2 (segment_correct w N s o t0 a a' W S0 P1 Ha Sg) Hr).
Qed.
End Path.
