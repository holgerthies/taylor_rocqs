(*
   Bounds for one step of the solver on balls

   The functions on polynomials are computed on bounds of balls to bound the computations on
   balls (transfer.v). This bounds the step sizes from below and the diameters after one step.

   Definitions:
     CoeffNorm C, CoeffNormSound == rational bounds for the norms of the coefficients
     const_rel w a b == b encloses a coefficient of norm at most a, with diameter O(2^-w)
     coeff_bounds N M == bounds of the Taylor coefficients at balls with points of norm at
         most M
     growth_const N M, rounding_const N M == the constants A and C in step_bound for Taylor
         order N and points of norm at most M

   Main results:
     coeffs_bounded : for balls with points of norm at most M and diameters at most
         r <= 1, the balls for the Taylor coefficients satisfy these bounds
     step_bound : a step of size h from balls with points of norm at most M and diameters at
         most r <= 1 gives diameters at most (1 + A h) r + C 2^-w plus twice the
         truncation error
     step_size_spec : the truncation error of a step of size 2^-s, for s = step_size j r
*)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean powers formalsolution polynomial mpolynomial polyivp coefficients transfer taylorcoeffs normedspace.
Require Import odesolution polystep ball rounding ballstep ballsolver real_solver.
Local Open Scope Q_scope.
Local Infix "<=" := (CRle _) : algebra_scope.

Definition cvec {T} (n : nat) (x : T) : @tuple n T := proj1_sig (seq_to_tuple (def := x) (fun _ => x) n).

Lemma cvec_nth {T} n (x : T) i a : (i < n)%nat -> tuple_nth i (cvec n x) a = x.
Proof.
  intros Hi. unfold cvec. destruct (seq_to_tuple _ _) as [t Tt]. cbn [proj1_sig].
  rewrite (tuple_nth_indep t i a x) by auto. apply Tt; auto.
Qed.

(** * The diameter after evaluating a Taylor polynomial *)
Section TaylorDiameter.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NA : NormedAlgebra (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)}.
Local Notation bounded := (bounded (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation real_bounded := (rounding.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation loss := (bt_loss (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation diam := (bt_diam (Bt := Bt)).
#[local] Existing Instance bt_setoid.
Variable K : Q.
Hypotheses (K8 : 8 <= K) (HK : Qabs loss <= K).
#[local] Instance maj_ring3 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp3 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops3 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
#[local] Instance tr_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance tr_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance tr_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Instance tr_bt_ring : @RawRing Bt _ := bt_rawRing w.

(* the bounds xs hold for the coefficients cs *)
Variables (xs : list maj) (cs : list Bt) (M rho : Q) (s : Z).
Hypotheses (rho0 : 0 <= rho) (rho1 : rho <= 1) (s0 : (0 <= s)%Z) (sw : (s <= w)%Z).
Hypothesis Hc : Forall2 (bounded w rho) cs (Maj M 1 0 :: xs).

Let h := Qmake 1 (Z.to_pos (Z.shiftl 1 s)).
(* the bounds for the Taylor polynomial at h <= 1; the coefficient of order 0 is y_i *)
Definition taylor_maj h' := maj_add K (Maj M 1 0) (maj_mul K (Maj h' 0 0) (eval_poly xs (Maj 1 0 0))).
Definition taylor_unit := taylor_maj 1.
(* the rounding errors in units of 2^-w, where the widening is by at most v *)
Definition taylor_round v := mu taylor_unit + K * (1 + 3 * v + mc taylor_unit + mr taylor_unit + 2 * mu taylor_unit).

Lemma bounded_h h' : h <= h' -> real_bounded w rho (B (Z.shiftl 1 (w - s)) 0) (Maj h' 0 0).
Proof.
  intros Hh. assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia). unfold rounding.bounded. rewrite real_bounded_by. unfold sup. cbn [m e mc mr mu]. rewrite !Z.shiftl_1_l.
  assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia). assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
  assert (E : (2 ^ w = 2 ^ (w - s) * 2 ^ s)%Z) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Z0 : Qeq (0 # Z.to_pos (2 ^ w)) 0) by reflexivity.
  split; [repeat split; try lra; try discriminate|]. split; [discriminate|]. change (2 * 0)%Z with 0%Z. split; [|lra].
  rewrite Z.abs_eq, Z.add_0_r by (try (rewrite Z.add_0_r); apply Z.pow_nonneg; lia).
  assert (Eh : Qeq (2 ^ (w - s) # Z.to_pos (2 ^ w)) (1 # Z.to_pos (2 ^ s))) by (unfold Qeq; cbn [Qnum Qden]; rewrite !Z2Pos.id by lia; lia).
  rewrite Eh. fold h. rewrite <- (Z.shiftl_1_l s). fold h. lra.
Qed.

Definition taylor_ball := eval_poly_act (bt_act w) cs (B (Z.shiftl 1 (w - s)) 0).

Lemma taylor_diam v V' : (0 <= v)%Z -> inject_Z v * ulp w <= V' ->
  diam w (bt_widen w taylor_ball v) <=
  (1 + mr taylor_unit * h) * rho + 2 * (inject_Z v * ulp w) + taylor_round V' * ulp w.
Proof.
  intros v0 v2. assert (K0 : 0 <= K) by lra. pose proof (real_loss (CR := CR) K K8) as KR.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  assert (h1 : h <= 1) by (unfold h, QArith_base.Qle; cbn [Qnum Qden]; lia).
  set (X := taylor_maj h). set (V := taylor_unit).
  assert (BX : bounded w rho taylor_ball X /\ mr X <= 1 + mr V * h /\ mc X <= mc V /\ mr X <= mr V /\ mu X <= mu V).
  { unfold taylor_ball, X, V, taylor_unit, taylor_maj. inversion Hc as [|c0 ? cs' ? H0 HC E1 E2]; subst. cbn [eval_poly_act].
    assert (BT : bounded w rho (eval_poly_act (bt_act w) cs' (B (Z.shiftl 1 (w - s)) 0)) (eval_poly xs (Maj 1 0 0))).
    { apply (eval_poly_act_rel (bounded w rho) (real_bounded w rho) (bt_act w) mul); [apply bE_zero; auto|intros; apply bE_add; auto|intros; apply bE_act; auto|exact HC|apply bounded_h, h1]. }
    set (U := eval_poly xs (Maj 1 0 0)) in *. split.
    - apply bE_add; auto. apply bE_act; auto. apply bounded_h, Qle_refl.
    - destruct BT as [[U0 [U1 U2]] _]. destruct H0 as [[P0 [P1 P2]] _]. cbn [maj_add maj_mul maj_round mc mr mu] in *.
      assert (M' : forall t, 0 <= t -> 0 <= h * t <= t) by (intros t t0; split; [apply Qmult_le_0_compat; auto|rewrite <- (Qmult_1_l t) at 2; apply Qmult_le_compat_r; auto]).
      pose proof (M' _ U0). pose proof (M' _ U1). pose proof (M' _ U2).
      clearbody U.
      assert (E1 : 2 * (0 * (mc U + mr U) + (h + 0) * mu U) + 3 * (0 * mu U) <= 2 * (0 * (mc U + mr U) + (1 + 0) * mu U) + 3 * (0 * mu U)) by lra.
      set (z1 := 2 * (0 * (mc U + mr U) + (h + 0) * mu U) + 3 * (0 * mu U)) in *.
      set (z2 := 2 * (0 * (mc U + mr U) + (1 + 0) * mu U) + 3 * (0 * mu U)) in *.
      assert (E2 : K * (1 + h * mc U + (h * mr U + 0 * mc U + 0 * mr U) + 2 * z1) <= K * (1 + 1 * mc U + (1 * mr U + 0 * mc U + 0 * mr U) + 2 * z2)) by (apply Qmult_le_l'; lra).
      set (z3 := K * (1 + h * mc U + _ + _)) in *. set (z4 := K * (1 + 1 * mc U + _ + _)) in *.
      split; [assert (Qeq ((1 + (1 * mr U + 0 * mc U + 0 * mr U)) * h) (h + h * mr U)) by ring; lra|]. split; [lra|]. split; [lra|].
      assert (K * (1 + (M + h * mc U) + (1 + (h * mr U + 0 * mc U + 0 * mr U)) + 2 * (0 + (z1 + z3))) <=
              K * (1 + (M + 1 * mc U) + (1 + (1 * mr U + 0 * mc U + 0 * mr U)) + 2 * (0 + (z2 + z4)))) by (apply Qmult_le_l'; lra).
      lra. }
  destruct BX as [[NX BX] [Dr [V1 [V4 V3]]]]. destruct NX as [X0 [X1 X2]].
  pose proof (ulp_bounds w) as [u0 u1].
  destruct (widen_rounded w taylor_ball v _ _ w0 v0 BX) as [_ [_ [_ W]]]. set (tu := inject_Z v * ulp w) in *.
  assert (tu0 : 0 <= tu) by (apply Qmult_le_0_compat; [change 0 with (inject_Z 0); rewrite <- Zle_Qle; exact v0|lra]).
  destruct (maj_sums_nonneg w rho (conj rho0 rho1) X (conj X0 (conj X1 X2))) as [C0 D0].
  assert (Dx : mr X * rho <= (1 + mr V * h) * rho) by (apply Qmult_le_compat_r; auto).
  assert (Dy : mr X * rho <= mr X * 1) by (apply Qmult_le_l'; auto).
  assert (BC := Qle_refl (mc X + mu X * ulp w)). set (ct := mc X + mu X * ulp w) in W, C0, BC at 1. clearbody ct.
  assert (BR := Qle_refl (mr X * rho + mu X * ulp w)). set (rt := mr X * rho + mu X * ulp w) in W, D0, BR at 1. clearbody rt.
  assert (U1 : mu X * ulp w <= mu V * ulp w) by (apply Qmult_le_compat_r; lra).
  assert (U2 : mu V * ulp w <= mu V * 1) by (apply Qmult_le_l'; lra).
  assert (LB : loss * (1 + (ct + tu) + (rt + 2 * tu)) <= K * (1 + 3 * V' + mc V + mr V + 2 * mu V)).
  { apply (Qle_trans _ (K * (1 + (ct + tu) + (rt + 2 * tu)))); [apply Qmult_le_compat_r; [apply (loss_le K HK)|lra]|apply Qmult_le_l'; lra]. }
  assert (loss * (1 + (ct + tu) + (rt + 2 * tu)) * ulp w <= K * (1 + 3 * V' + mc V + mr V + 2 * mu V) * ulp w) by (apply Qmult_le_compat_r; lra).
  unfold taylor_round. fold V. rewrite Qmult_plus_distr_l. lra.
Qed.

End TaylorDiameter.

Section PolyMWith.
Context {X Y A B : Type} `{FA : RawFieldOps (A := A)} `{FB : RawFieldOps (A := B)}
        `{SX : Setoid X} `{SY : Setoid Y} `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variables (R : X -> Y -> Prop) (U : A -> B -> Prop) (n1 : X -> A) (n2 : Y -> B).
Hypotheses (R0 : R zero zero) (R1 : R one one)
  (Radd : forall a b a' b', R a b -> R a' b' -> R (add a a') (add b b'))
  (Rmul : forall a b a' b', R a b -> R a' b' -> R (mul a a') (mul b b'))
  (Un : forall x y, R x y -> U (n1 x) (n2 y)) (U0 : U zero zero)
  (Uadd : forall a b a' b', U a b -> U a' b' -> U (add a a') (add b b'))
  (Umul : forall a b a' b', U a b -> U a' b' -> U (mul a a') (mul b b'))
  (Umax : forall a b a' b', U a b -> U a' b' -> U (max a a') (max b b')).

Lemma poly_M_with_rel d rho rho' (p : @tuple (S d) (@mpoly X (S d))) q y z : U rho rho' ->
  trel (mrel R (S d)) p q -> trel R y z -> U (poly_M_with n1 rho p y) (poly_M_with n2 rho' q z).
Proof.
  intros Hr Hp Hy. unfold poly_M_with. apply Umax; auto.
  apply (poly_vec_bound_with_rel R U n1 n2); auto.
  apply (shift_mpoly_rel R R0 R1 Radd Rmul); auto.
Qed.
End PolyMWith.

(** * Bounds for the coefficients *)
Lemma mrel_map_self {X Z} (S : X -> Z -> Prop) (g : X -> Z) n p :
  (forall a, S a (g a)) -> mrel S n p (mpoly_map g p).
Proof. intros G. revert p. induction n; simpl; auto. intros p. induction p; constructor; auto. Qed.

Class CoeffNorm (C : Type) := c_norm : C -> Q.

Section CoeffNormSound.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{RawRingWithOpp (A := C)} `{!CoeffBall C Bt} `{!CoeffNorm C}.

Class CoeffNormSound := {
  c_norm_nonneg c : 0 <= c_norm c;
  c_norm0 : c_norm (zero : C) <= 0;
  c_norm1 : c_norm (one : C) <= 1;
  c_norm_add (a b : C) : c_norm (add a b) <= c_norm a + c_norm b;
  c_norm_mul (a b : C) : c_norm (mul a b) <= c_norm a * c_norm b;
  c_ball_rounded w : (0 <= w)%Z -> forall c n, rounded (CR := CR) (E := E) (Bt := Bt) bt_loss w (c_ball w c n) (c_norm c * (1 # n)) 0 }.
End CoeffNormSound.

#[global] Instance real_coeff_norm : CoeffNorm Qr := fun c => Qabs (qr c).

#[global] Instance real_coeff_norm_sound `{CR : ConstructiveReals} :
  CoeffNormSound (CR := CR) (E := CRcarrier CR) (Bt := ball) (C := Qr).
Proof.
  constructor; cbv [c_norm real_coeff_norm].
  - intros c. apply Qabs_nonneg.
  - unfold QArith_base.Qle; simpl; lia.
  - unfold QArith_base.Qle; simpl; lia.
  - intros a b. cbn [qr add Qr_rawRing]. rewrite Qred_correct. apply Qabs_triangle.
  - intros a b. cbn [qr mul Qr_rawRing]. rewrite Qred_correct, Qabs_Qmult. apply Qle_refl.
  - intros w w0 c n. replace (Qabs (qr c) * (1 # n)) with (Qabs (qr c * (1 # n))); [apply (of_Q_rounded w w0)|].
    destruct (qr c) as [a b]. unfold Qabs, QArith_base.Qmult. cbn [Qnum Qden]. rewrite !Z.mul_1_r. reflexivity.
Qed.

Section Coefficients.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NA : NormedAlgebra (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CB : !CoeffBall C Bt} `{CN : !CoeffNorm C}
  `{CNS : !CoeffNormSound (CR := CR) (E := Ev) (Bt := Bt) (C := C)}.
Local Notation bounded := (bounded (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation real_bounded := (rounding.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation loss := (bt_loss (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation diam := (bt_diam (Bt := Bt)).
#[local] Existing Instance bt_setoid.
Context {d : nat} (rhs : @tuple (S d) (PolyExpr C)).
Variable K : Q.
Hypotheses (K8 : 8 <= K) (HK : Qabs loss <= K).
#[local] Instance maj_ring4 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp4 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops4 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.

(* b encloses a coefficient of norm at most a, and its diameter is at most a constant times 2^-w *)
Definition const_rel w (a : Q) (b : Bt) := 0 <= a /\ rounded (CR := CR) (E := Ev) K w b a 0.

Definition fabs : @tuple (S d) (@mpoly Q (S d)) := tuple_map (mpoly_map c_norm) (vecp (fun c : C => c) (S d) rhs).

Definition norm_rel (c : C) (a : Q) := c_norm c <= a.

Lemma rhs_norm_rel : trel (mrel norm_rel (S d)) (vecp (fun c : C => c) (S d) rhs) fabs.
Proof.
  intros i Hi a b. unfold fabs. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly C (S d))) by auto.
  rewrite (tuple_nth_indep _ i a zero) by (unfold vecp; rewrite ?tuple_map_length; auto).
  apply mrel_map_self. intros c. unfold norm_rel. apply Qle_refl.
Qed.

Lemma rounded_const_weaken w k (b : Bt) c c' : 0 <= K -> k <= K -> 0 <= c <= c' ->
  rounded (CR := CR) (E := Ev) k w b c 0 -> rounded (CR := CR) (E := Ev) K w b c' 0.
Proof.
  intros K0 Hk [c0 Hc] Hb. pose proof (ulp_bounds w) as [u0 _].
  assert (k * (1 + c + 0) <= K * (1 + c' + 0)).
  { apply (Qle_trans _ (K * (1 + c + 0))); [apply Qmult_le_compat_r; lra|apply Qmult_le_l'; lra]. }
  assert (k * (1 + c + 0) * ulp w <= K * (1 + c' + 0) * ulp w) by (apply Qmult_le_compat_r; lra).
  apply (bounded_by_weaken _ _ _ _ _ _ Hb); lra.
Qed.

Lemma norm_rel_const w (w0 : (0 <= w)%Z) n q a : norm_rel q a -> const_rel w ((1 # n) * a) (c_ball w q n).
Proof.
  unfold norm_rel, const_rel. intros Hq. pose proof (c_norm_nonneg q). pose proof (loss_le K HK) as [L K0].
  assert (n0 : 0 <= 1 # n) by discriminate.
  assert (H1 : c_norm q * (1 # n) <= (1 # n) * a) by (rewrite Qmult_comm; apply Qmult_le_l'; auto).
  assert (H2 : 0 <= c_norm q * (1 # n)) by (apply Qmult_le_0_compat; auto).
  split; [lra|]. exact (rounded_const_weaken w _ _ _ _ K0 L (conj H2 H1) (c_ball_rounded w w0 q n)).
Qed.

Lemma const_rel_proper w a a' b : Qeq a a' -> const_rel w a b -> const_rel w a' b.
Proof.
  intros E [A0 Hb]. split; [lra|]. apply (rounded_const_weaken w K b a a'); auto; [apply (loss_le K HK)|apply Qle_refl|lra].
Qed.

Lemma rhs_bounded w (w0 : (0 <= w)%Z) : trel (mrel (const_rel w) (S d)) fabs (ball_rhs w d rhs).
Proof.
  intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly C (S d))) by auto.
  apply (mrel_map norm_rel); [|apply rhs_norm_rel; auto].
  intros q x Hq. apply (const_rel_proper w ((1 # 1) * x)); [ring|apply norm_rel_const; auto].
Qed.

(* the bounds for the Taylor coefficients at balls with points of norm at most M *)
Definition norm_maj n (c : C) : maj := cst K ((1 # n) * c_norm c).
Definition coeff_bounds N M : list (list maj) :=
  taylor_table (fun n => maj_mul K (norm_maj (Pos.of_succ_nat n) one)) (norm_maj 1) rhs N (cvec (S d) (Maj M 1 0)).

Lemma coeff_bounds_hd N M i : (i < S d)%nat -> exists xs, column i (coeff_bounds N M) = Maj M 1 0 :: xs.
Proof.
  intros Hi. exists (tl (column i (coeff_bounds N M))).
  assert (Hc : nth i (proj1_sig (cvec (S d) (Maj M 1 0))) (zero : maj) = Maj M 1 0)
    by (etransitivity; [|exact (cvec_nth (S d) (Maj M 1 0) i (zero : maj) Hi)]; destruct (cvec (S d) (Maj M 1 0)); reflexivity).
  unfold coeff_bounds, taylor_table, column. destruct N; cbn [coeffs_from map tl]; rewrite Hc; reflexivity.
Qed.

Lemma coeffs_bounded w (w0 : (0 <= w)%Z) N M r (y : @tuple (S d) Bt) i : 0 <= r <= 1 -> 
  (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M r) ->
  Forall2 (bounded w r) (column (X_rawRing := bt_rawRing w) i (ball_coeffs w d rhs N y)) (column i (coeff_bounds N M)).
Proof.
  intros r01 Hy. pose proof (loss_le K HK) as [_ K0].
  assert (Hn : forall n c, bounded w r (c_ball w c n) (norm_maj n c)).
  { intros n c. destruct (norm_rel_const w w0 n c (c_norm c) (Qle_refl _)). apply bounded_const; auto. }
  apply (taylor_table_rel (RX := bt_rawRing w) (bounded w r)); [apply bE_zero; auto|apply bE_one; auto|intros; apply bE_add; auto|intros; apply bE_mul; auto| |intros c; apply Hn|].
  - intros n a b Hab. apply bE_mul; auto.
  - intros k Hk a b. rewrite (tuple_nth_indep y k a (bt_zero w)), cvec_nth by auto. apply bounded_input, Hy, Hk.
Qed.

Definition kmax (M : Q) : nat := Z.to_nat (Z.log2_up (Qceiling (M + 1 + 2 * K * (2 + M)))).

Definition radius_max (M : Q) : Q :=
  let P := poly_M (Maj (qpow 2 (kmax M)) 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M 1 0)) in
  4 * (mc P + mr P + 2 * mu P).

(* the constants in the bound for the diameters after a step from balls with points of norm
   at most M *)
Definition growth_const (N : nat) (M : Q) : Q :=
  fold_right Qmax 0 (map (fun i => mr (taylor_unit K (tl (column i (coeff_bounds N M))) M)) (seq 0 (S d))).
Definition rounding_const (N : nat) (M : Q) : Q :=
  fold_right Qmax 0 (map (fun i => taylor_round K (tl (column i (coeff_bounds N M))) M (2 * qpow 2 (kmax M) + 2)) (seq 0 (S d))) + 4.

Lemma rounding_const_ge4 N M : 4 <= rounding_const N M.
Proof.
  unfold rounding_const.
  pose proof (fold_max_nonneg (fun i => taylor_round K (tl (column i (coeff_bounds N M))) M (2 * qpow 2 (kmax M) + 2)) (seq 0 (S d))). lra.
Qed.

Section RadiusBound.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
#[local] Instance rb_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance rb_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance rb_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Instance rb_bt_ring : @RawRing Bt _ := bt_rawRing w.

Lemma weight_le (y : @tuple (S d) Bt) M rho : 0 <= rho <= 1 ->
  (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M rho) ->
  (weight_exp w y <= kmax M)%nat.
Proof.
  intros r01 Hy. assert (M0 : 0 <= M) by exact (proj1 (Hy 0%nat ltac:(lia))). unfold weight_exp, kmax.
  assert (KM : 0 <= 2 * K * (2 + M)) by (apply Qmult_le_0_compat; lra).
  set (X := M + 1 + 2 * K * (2 + M)) in *. assert (X1 : 1 <= X) by (unfold X; lra).
  set (L := Z.log2_up (Qceiling X)).
  assert (L0 : (0 <= L)%Z) by apply Z.log2_up_nonneg.
  assert (c1 : (1 <= Qceiling X)%Z).
  { rewrite Zle_Qle. pose proof (Qle_ceiling X). change (inject_Z 1) with 1. lra. }
  assert (CL : X <= inject_Z (2 ^ L)).
  { apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle.
    apply (proj2 (Z.log2_up_le_pow2 (Qceiling X) L ltac:(lia))). unfold L. lia. }
  pose proof (p_ge1 w w0) as P1.
  match goal with |- (Z.to_nat (Z.log2 ?Y - w) <= _)%nat => assert (F : (Y <= 2 ^ (w + L))%Z); [|set (FX := Y) in *] end.
  { assert (Hl : forall i, In i (seq 0 (S d)) -> (i < S d)%nat) by (intros i I; apply in_seq in I; lia).
    induction (seq 0 (S d)) as [|i l IH]; simpl; [apply Z.pow_nonneg; lia|].
    apply Z.max_lub; [apply IH; intros; apply Hl; simpl; auto|].
    pose proof (sup_bounded w rho r01 _ _ (bE_norm K HK w w0 rho r01 _ _ (bounded_input _ _ _ _ (Hy i (Hl i (or_introl eq_refl)))))) as Hs.
    cbn [mc mr mu maj_round] in Hs. unfold sup in Hs.
    pose proof (Qmake_mul_p (Z.abs (m (bt_norm w (tuple_nth i y (bt_zero w)))) + e (bt_norm w (tuple_nth i y (bt_zero w)))) _ (shiftl_pos w w0)) as Es.
    set (sz := _ # _) in Hs, Es.
    set (P := inject_Z (Z.shiftl 1 w)) in *.
    assert (EP : Qeq (inject_Z (2 ^ (w + L))) (P * inject_Z (2 ^ L))) by (unfold P; rewrite Z.shiftl_1_l, Z.pow_add_r, inject_Z_mult by lia; reflexivity).
    rewrite Zle_Qle, <- Es, EP.
    assert (K * (1 + M + 1 + 2 * 0) <= K * (2 + M)) by (apply Qmult_le_l'; lra).
    assert (Sz : sz <= inject_Z (2 ^ L)) by (unfold X in CL; lra).
    apply (Qle_trans _ (inject_Z (2 ^ L) * P)); [apply Qmult_le_compat_r; lra|]. rewrite Qmult_comm. apply Qle_refl. }
  assert (Lg : (Z.log2 FX <= w + L)%Z).
  { rewrite <- (Z.log2_pow2 (w + L)) by lia. apply Z.log2_le_mono. exact F. }
  lia.
Qed.

Lemma bounded_bpow2 k r c : qpow 2 k <= c -> real_bounded w r (bpow2 w k) (Maj c 0 0).
Proof.
  rewrite qpow2. intros Hc.
  assert (N0 : (0 <= 2 ^ Z.of_nat k)%Z) by (apply Z.pow_nonneg; lia).
  assert (W : (0 <= 2 ^ w)%Z) by (apply Z.pow_nonneg; lia).
  assert (Q0 : 0 <= inject_Z (2 ^ Z.of_nat k)) by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
  unfold rounding.bounded. rewrite real_bounded_by. unfold sup. cbn [bpow2 m e mc mr mu]. change (2 * 0)%Z with 0%Z. rewrite Z.add_0_r. rewrite !(size_ulp w).
  change (inject_Z 0) with 0. split; [lra|]. split; [lia|]. split; [|lra].
  replace (Z.abs (Z.shiftl 1 (w + Z.of_nat k))) with (Z.shiftl 1 w * 2 ^ Z.of_nat k)%Z
    by (rewrite !Z.shiftl_1_l, Z.pow_add_r by lia; lia).
  rewrite inject_Z_mult.
  assert (E : Qeq (inject_Z (Z.shiftl 1 w) * inject_Z (2 ^ Z.of_nat k) * ulp w) (inject_Z (2 ^ Z.of_nat k) * (ulp w * inject_Z (Z.shiftl 1 w)))) by ring.
  rewrite E, ulp_p by auto. lra.
Qed.

Lemma radius_bounded (y : @tuple (S d) Bt) M rho : 0 <= rho <= 1 ->
  (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M rho) ->
  0 <= radius w (weight_exp w y) (ball_rhs w d rhs) y <= radius_max M.
Proof.
  intros r01 Hy. assert (K0 : 0 <= K) by lra. pose proof (real_loss (CR := CR) K K8) as KR.
  set (k := weight_exp w y). assert (Kk : (k <= kmax M)%nat) by (apply (weight_le y M rho); auto).
  assert (Bk : real_bounded w rho (bpow2 w k) (Maj (qpow 2 (kmax M)) 0 0)).
  { apply bounded_bpow2. rewrite !qpow2, <- Zle_Qle. apply Z.pow_le_mono_r; lia. }
  assert (Hp : trel (mrel (bounded w rho) (S d)) (ball_rhs w d rhs) (tuple_map (mpoly_map (cst K)) fabs)).
  { intros i Hi a b. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
    apply (mrel_map (const_rel w)); [intros u v [Hu Hv]; apply bounded_const; auto|]. apply (rhs_bounded w w0 i Hi zero a). }
  unfold radius, radius_max. cbv zeta.
  set (P := poly_M (Maj (qpow 2 (kmax M)) 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M 1 0))).
  assert (B : real_bounded w rho (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y) P).
  { apply (poly_M_with_rel (bounded w rho) (real_bounded w rho)); auto.
    - apply bE_zero; auto.
    - apply bE_one; auto.
    - intros; apply bE_add; auto.
    - intros; apply bE_mul; auto.
    - intros; apply bE_norm; auto.
    - exact (bE_zero (CR := CR) (E := CRcarrier CR) (Bt := ball) K KR w w0 rho r01).
    - intros a b a' b' Ha Ha'. exact (bE_add (CR := CR) (E := CRcarrier CR) (Bt := ball) K KR w w0 rho r01 _ _ _ _ Ha Ha').
    - intros a b a' b' Ha Ha'. exact (bE_mul (CR := CR) (E := CRcarrier CR) (Bt := ball) K KR w w0 rho r01 _ _ _ _ Ha Ha').
    - intros; apply bounded_max; auto.
    - intros i Hi a b. rewrite (tuple_nth_indep y i a (bt_zero w)), cvec_nth by auto. apply bounded_input, Hy, Hi. }
  pose proof (sup_bounded w rho r01 _ _ B) as U.
  assert (Sp : 0 <= sup w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y)).
  { destruct B as [_ Be]. rewrite real_bounded_by in Be. destruct Be as [Be _]. apply size_nonneg. lia. }
  set (sp := sup w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y)) in *.
  assert (sp <= mc P + mr P + 2 * mu P) by lra.
  assert (tk : 0 <= Qmake 1 (two_pow k) <= 1) by (unfold QArith_base.Qle; simpl; lia).
  set (tw := Qmake 1 (two_pow k)) in *.
  assert (0 <= sp * tw <= sp) by nra.
  assert (Qeq (4 * sp * tw) (4 * (sp * tw))) by ring. split; nra.
Qed.

Local Notation len s := (1 # Z.to_pos (Z.shiftl 1 s)).
Local Notation trunc y N s := (trunc_error N (weight_exp w y) (radius w (weight_exp w y) (ball_rhs w d rhs) y) s).

(* A step of size h from balls with points of norm at most M and diameters at most r <= 1
   gives balls with diameters at most (1 + A h) r + 2 trunc + C 2^-w. *)
Lemma step_bound N (y y' : @tuple (S d) Bt) M r s : 0 <= r <= 1 ->
  (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M r) ->
  step w (ball_rhs w d rhs) (ball_coeffs w d rhs) N s y = Some y' ->
  forall i, (i < S d)%nat -> diam w (tuple_nth i y' (bt_zero w)) <=
    (1 + growth_const N M * len s) * r + 2 * trunc y N s + rounding_const N M * ulp w.
Proof.
  intros [r0 r1] By Es. rename r into rho.
  assert (M0 : 0 <= M) by exact (proj1 (By 0%nat ltac:(lia))).
  pose proof (radius_bounded y M rho (conj r0 r1) By) as [R0 _].
  unfold trunc_error. set (h := 1 # Z.to_pos (Z.shiftl 1 s)) in *.
  change (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) with h.
  set (q := radius w (weight_exp w y) (ball_rhs w d rhs) y * h) in *.
  set (k := weight_exp w y) in *.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  assert (q0 : 0 <= q) by (unfold q; apply Qmult_le_0_compat; auto).
  unfold step, step_at in Es. rewrite trunc_ulps_eq in Es. unfold trunc_error in Es. cbv zeta in Es. fold k h q in Es.
  destruct (Qle_bool q (1 # 4) && Z.leb 0 s && Z.leb s w)%bool eqn:Cq; [|discriminate].
  rewrite !andb_true_iff, !Z.leb_le in Cq. destruct Cq as [[C4 C0] Cw]. apply Qle_bool_iff in C4.
  revert Es. destruct (seq_to_tuple _ _) as [t T]. cbn [proj1_sig]. intros Es. injection Es as <-.
  intros i Hi. rewrite T by auto.
  set (tq := qpow 2 k * (2 * qpow q (S N))) in *.
  assert (tq0 : 0 <= tq) by (apply Qmult_le_0_compat; [apply qpow_nonneg; discriminate|apply Qmult_le_0_compat; [discriminate|apply qpow_nonneg, q0]]).
  pose proof (ulp_bounds w) as [u0 u1]. pose proof (ulp_p w w0) as Up. pose proof (p_ge1 w w0) as P1.
  pose proof (Qceiling_lt (tq * inject_Z (Z.shiftl 1 w))) as U. pose proof (Qle_ceiling (tq * inject_Z (Z.shiftl 1 w))) as U'.
  change (Qceiling (tq * inject_Z (Z.shiftl 1 w))) with (ulps w tq) in U, U'.
  set (t' := ulps w tq) in *. set (P := inject_Z (Z.shiftl 1 w)) in *.
  assert (t'0 : (0 <= t')%Z) by (rewrite Zle_Qle; apply (Qle_trans _ (tq * P)); [apply Qmult_le_0_compat; lra|exact U']).
  assert (h1 : h <= 1) by (unfold h, QArith_base.Qle; cbn [Qnum Qden]; lia).
  assert (Tq : tq <= 2 * qpow 2 (kmax M)).
  { pose proof (qpow_le1 q (S N) q0 ltac:(lra)) as Q1'. pose proof (qpow_nonneg q (S N) q0).
    assert (Gk : 0 <= qpow 2 k <= qpow 2 (kmax M)).
    { split; [apply qpow_nonneg; discriminate|]. rewrite !qpow2, <- Zle_Qle. pose proof (weight_le y M rho (conj r0 r1) By) as Kk.
      apply Z.pow_le_mono_r; [lia|]. unfold k. lia. }
    unfold tq. nra. }
  assert (Tu : inject_Z t' * ulp w <= tq + ulp w).
  { unfold Zminus in U. rewrite inject_Z_plus in U. change (inject_Z (- (1))) with (-1) in U.
    assert (inject_Z t' * ulp w <= (tq * P + 1) * ulp w) by (apply Qmult_le_compat_r; lra).
    assert (Qeq ((tq * P + 1) * ulp w) (tq + ulp w)) by (transitivity (tq * (ulp w * P) + ulp w); [ring|rewrite Up; ring]). lra. }
  assert (Tv : inject_Z (t' + 1) * ulp w <= tq + 2 * ulp w) by (rewrite inject_Z_plus, Qmult_plus_distr_l; change (inject_Z 1) with 1; lra).
  destruct (coeff_bounds_hd N M i Hi) as [xs Hx].
  pose proof (coeffs_bounded w w0 N M rho y i (conj r0 r1) By) as HL. rewrite Hx in HL.
  pose proof (taylor_diam K K8 HK w w0 xs _ M rho s r0 r1 C0 Cw HL (t' + 1)%Z (2 * qpow 2 (kmax M) + 2) ltac:(lia) ltac:(lra)) as TR.
  unfold taylor_ball in TR. fold h in TR.
  pose proof (fold_max_ge (fun i => mr (taylor_unit K (tl (column i (coeff_bounds N M))) M)) _ i (in_seq0 i (S d) Hi)) as GA.
  pose proof (fold_max_ge (fun i => taylor_round K (tl (column i (coeff_bounds N M))) M (2 * qpow 2 (kmax M) + 2)) _ i (in_seq0 i (S d) Hi)) as GB.
  cbv beta in GA, GB. rewrite Hx in GA, GB. cbn [tl] in GA, GB. fold (growth_const N M) in GA.
  pose proof (Qmult_le_compat_r _ _ (ulp w) GB ltac:(discriminate)) as GB'. cbv beta in GB'.
  pose proof (Qmult_le_compat_r _ _ _ (Qmult_le_compat_r _ _ _ GA h0) r0) as GA'.
  apply (Qle_trans _ _ _ TR). unfold rounding_const. rewrite Qmult_plus_distr_l. lra.
Qed.
End RadiusBound.
End Coefficients.

(** * The step sizes *)
Lemma shiftl_add a b : (0 <= a)%Z -> (0 <= b)%Z ->
  Qeq (inject_Z (Z.shiftl 1 (a + b))) (inject_Z (Z.shiftl 1 a) * inject_Z (Z.shiftl 1 b)).
Proof. intros A B. rewrite !Z.shiftl_1_l, Z.pow_add_r, inject_Z_mult by lia. reflexivity. Qed.

Lemma step_exp r : let L := Z.log2_up (Qceiling (4 * r)) in (0 <= L)%Z /\ 4 * r <= inject_Z (Z.shiftl 1 L).
Proof.
  intros L. split; [apply Z.log2_up_nonneg|]. apply (Qle_trans _ _ _ (Qle_ceiling _)).
  rewrite Z.shiftl_1_l, <- Zle_Qle. destruct (Z.le_gt_cases (Qceiling (4 * r)) 0) as [X|X].
  - pose proof (Z.pow_nonneg 2 L ltac:(lia)). lia.
  - apply Z.log2_log2_up_spec, X.
Qed.

Local Notation e2 k := (inject_Z (Z.shiftl 1 k)).

Lemma e2_pos k : (0 <= k)%Z -> 0 < e2 k.
Proof. intros K. change 0 with (inject_Z 0). rewrite <- Zlt_Qlt, Z.shiftl_1_l. apply Z.pow_pos_nonneg; lia. Qed.

Lemma e2_mono a b : (0 <= a <= b)%Z -> e2 a <= e2 b.
Proof. intros H. rewrite <- Zle_Qle, !Z.shiftl_1_l. apply Z.pow_le_mono_r; lia. Qed.

Lemma e2_large X : exists j, (0 <= j)%Z /\ X <= e2 j.
Proof.
  exists (Z.log2_up (Z.max 1 (Qceiling X))). split; [apply Z.log2_up_nonneg|].
  apply (Qle_trans _ _ _ (Qle_ceiling X)). rewrite <- Zle_Qle, Z.shiftl_1_l.
  apply (Z.le_trans _ (Z.max 1 (Qceiling X))); [lia|].
  apply (proj2 (Z.log2_up_le_pow2 (Z.max 1 (Qceiling X)) _ ltac:(lia))). lia.
Qed.

Lemma h_e2 s : (0 <= s)%Z -> Qeq ((1 # Z.to_pos (Z.shiftl 1 s)) * e2 s) 1.
Proof. intros S0. apply Qmake_mul_p. rewrite Z.shiftl_1_l. apply Z.pow_pos_nonneg; lia. Qed.

Lemma inv_le X t : (0 <= t)%Z -> X * e2 t <= 1 -> X <= 1 # Z.to_pos (Z.shiftl 1 t).
Proof.
  intros T0 H. apply (Qmult_le_r _ _ (e2 t) (e2_pos t T0)). rewrite h_e2 by exact T0. exact H.
Qed.

Lemma radius_ge1 {Bt} `{BO : BallOps Bt} {d} w k (p : @tuple (S d) (@mpoly Bt (S d))) (y : @tuple (S d) Bt) : (0 <= w)%Z -> 1 <= radius w k p y.
Proof.
  intros w0. unfold radius, poly_M_with.
  match goal with |- context [sup w (?f (bpow2 w k) ?x)] => set (X := x); change (f (bpow2 w k) X) with (bmax (bpow2 w k) X) end.
  clearbody X.
  assert (H : inject_Z (Z.shiftl 1 (Z.of_nat k)) <= sup w (bmax (bpow2 w k) X)).
  { unfold sup, bmax, bpow2. cbn [m e].
    rewrite Z.shiftl_1_l, (Z.shiftl_1_l (w + _)), Z.pow_add_r, Z.shiftl_1_l by lia.
    pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) w0). unfold QArith_base.Qle. cbn [Qnum Qden inject_Z].
    rewrite Z2Pos.id by lia. nia. }
  assert (E : Qeq (inject_Z (Z.shiftl 1 (Z.of_nat k)) * Qmake 1 (two_pow k)) 1).
  { rewrite Z.shiftl_1_l. unfold Qeq. cbn [Qnum Qden QArith_base.Qmult inject_Z]. rewrite Pos.mul_1_l, two_pow_Z. lia. }
  assert (T0 : 0 <= Qmake 1 (two_pow k)) by discriminate.
  pose proof (Qmult_le_compat_r _ _ _ H T0) as H1. lra.
Qed.

Lemma e2_pow t N : (0 <= t)%Z -> Qeq (qpow (e2 t) N) (e2 (t * Z.of_nat N)).
Proof.
  intros t0. induction N as [|N IH]; [rewrite Z.mul_0_r; reflexivity|].
  change (qpow (e2 t) (S N)) with (e2 t * qpow (e2 t) N). rewrite IH, <- shiftl_add by nia.
  replace (t * Z.of_nat (S N))%Z with (t + t * Z.of_nat N)%Z by lia. reflexivity.
Qed.

Lemma step_size_spec N k r g j s : (0 <= g)%Z -> (0 <= j)%Z -> (g <= (j + 2) * Z.of_nat N)%Z -> 1 <= r -> s = step_size j r ->
  (0 <= s)%Z /\ (g <= s * Z.of_nat N)%Z /\ trunc_error N k r s * e2 (s + g) <= 2 * (qpow 2 k * r).
Proof.
  intros g0 j0 Gu r1 Hs. unfold step_size in Hs. destruct (step_exp r) as [_ L1].
  assert (L2 : (2 <= Z.log2_up (Qceiling (4 * r)))%Z).
  { change 2%Z with (Z.log2_up 4). apply Z.log2_up_le_mono. rewrite Zle_Qle.
    apply (Qle_trans _ (4 * r)); [change (inject_Z 4) with 4; lra|apply Qle_ceiling]. }
  set (l := Z.log2_up (Qceiling (4 * r))) in *.
  set (u := (j + 2)%Z) in *. assert (s0 : (0 <= s)%Z) by lia. assert (u0 : (0 <= u)%Z) by lia.
  split; [exact s0|]. split; [assert (u <= s)%Z by lia; nia|].
  unfold trunc_error. set (h := Qmake 1 (Z.to_pos (Z.shiftl 1 s))). pose proof (h_e2 s s0) as hs. fold h in hs.
  assert (h0 : 0 < h) by reflexivity. set (q := r * h). assert (q0 : 0 <= q) by (unfold q; nra).
  assert (Qu : q * e2 u <= 1).
  { assert (Eu : Qeq (e2 l * e2 u) (4 * e2 s)).
    { rewrite <- shiftl_add by lia. replace (l + u)%Z with (2 + s)%Z by lia. rewrite shiftl_add by lia. reflexivity. }
    pose proof (e2_pos u u0). assert (hu : 0 <= h * e2 u) by nra.
    pose proof (Qmult_le_compat_r _ _ _ L1 hu) as X.
    assert (E1 : Qeq (e2 l * (h * e2 u)) 4) by (transitivity (h * (e2 l * e2 u)); [ring|rewrite Eu; transitivity (4 * (h * e2 s)); [ring|rewrite hs; ring]]).
    assert (E2 : Qeq (4 * r * (h * e2 u)) (4 * (q * e2 u))) by (unfold q; ring). lra. }
  assert (Qn : qpow q N * e2 g <= 1).
  { pose proof (e2_pos u u0) as U. pose proof (qpow_le1 (q * e2 u) N (Qmult_le_0_compat _ _ q0 (Qlt_le_weak _ _ U)) Qu) as X. rewrite qpow_mul, (e2_pow u N u0) in X.
    apply (Qle_trans _ _ _ (Qmult_le_l' _ _ _ (qpow_nonneg q N q0) (e2_mono g _ (conj g0 Gu))) X). }
  assert (k0 : 0 <= qpow 2 k) by (apply qpow_nonneg; discriminate).
  change (qpow q (S N)) with (q * qpow q N). rewrite shiftl_add by lia.
  assert (E : Qeq (qpow 2 k * (2 * (q * qpow q N)) * (e2 s * e2 g)) (2 * (qpow 2 k * r) * (qpow q N * e2 g))).
  { unfold q at 1. transitivity (2 * (qpow 2 k * r) * (qpow q N * e2 g) * (h * e2 s)); [ring|rewrite hs; ring]. }
  rewrite E. assert (0 <= 2 * (qpow 2 k * r)) by nra. nra.
Qed.
