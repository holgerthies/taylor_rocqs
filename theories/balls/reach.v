(*
   The solver reaches every time up to which the solution exists

   The only assumption on the operations on balls is that their rounding errors are
   bounded. The functions on polynomials are computed on bounds of balls to bound the
   computations on balls (transfer.v). This bounds the step sizes from below and the
   diameters after one step. The diameters of a whole run are then bounded by a discrete
   version of Gronwall's inequality.

   Definitions:
     bounded_by w b c d == all points of b have norm at most c, and its diameter is at
         most d
     rounded K w b c d == the same up to an error of K (1 + c + d) 2^-w
     BoundedRounding == the results of the operations are rounded in this sense
     CoeffNorm C, CoeffNormSound == rational bounds for the norms of the coefficients
     ApproxRounded == the same for the ball that approximates a point
     maj, Maj B A C == bounds for a ball computed from balls of diameter at most r <= 1:
         norm of the points at most B + C 2^-w and diameter at most A r + C 2^-w
     bounded w r b x == the bound x holds for the ball b
     const_rel w a b == b encloses a coefficient of norm at most a, with diameter O(2^-w)
     eval_growth p R, eval_bound p R, eval_rounding p R == the constants A, B and C in
         eval_bounded
     growth_const N M, rounding_const N M == the constants A and C in step_bound for Taylor
         order N and points of norm at most M
     diam_bound eta n t == the bound 2 eta (1 + t)^n - eta for the diameters after time t,
         where the errors of a step of size h are at most eta h
     error_invariant == the diameters after the steps of a run satisfy this bound
     attempt m w j == precision and j after m attempts

   Main results:
     eval_bounded : the value of a polynomial on balls with points of norm at most R and
         diameters at most r <= 1 has norm at most B and diameter at most A r + C 2^-w
     step_bound : a step of size h from balls with points of norm at most M and diameters at
         most r <= 1 gives diameters at most (1 + A h) r + C 2^-w plus twice the
         truncation error
     step_size_le : the step sizes are bounded from below
     step_errors : the truncation and rounding errors of a step of size h are at most eta h
     step_diam : step_bound for a step of a run
     gronwall_step : such steps preserve the bound diam_bound
     error_invariant_run : so it holds for the diameters of every run up to time T
     run_extends : for enough precision, every run before T can be extended by a step
     solver_reaches : if the solution exists on [0, T], then choose_steps reaches T for
         large enough bounds on the precision and the number of steps
     approx_run_reaches : and for every order N >= 1 and eps > 0 there are parameters such that
         approx_run reaches T and all its balls have diameter at most eps
     solution_iff_reaches : a solution on [0, T] exists if and only if choose_steps
         reaches T for some bounds
     solver_reaches_real : the case of real problems
*)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass ConstructiveEpsilon.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean powers formalsolution polynomial polyivp transfer normedspace.
Require Import derivative odesolution polystep ball breal ballstep ballsolver ballreal.
Require Import odecorrect.
Local Open Scope Q_scope.
Local Infix "<=" := (CRle _) : algebra_scope.

#[global] Instance Q_rawRing : @RawRing Q _ :=
  {| zero := 0%Q; one := 1%Q; add := QArith_base.Qplus; mul := QArith_base.Qmult |}.
#[global] Instance Q_rawRingWithOpp : @RawRingWithOpp Q _ _ := {| opp := QArith_base.Qopp |}.
#[global] Instance Q_rawFieldOps : @RawFieldOps Q _ _ _ :=
  {| inject_Q := fun q => q; abs := Qabs; max := Qminmax.Qmax; inv_approx := QArith_base.Qinv;
     upper := fun q => Z.to_nat (Qceiling q) |}.
#[global] Instance Q_semiRing : SemiRing (A := Q).
Proof. constructor; simpl; intros; try ring; [apply Qplus_comp|apply Qmult_comp]. Defined.
#[global] Instance Q_ring : Ring (A := Q).
Proof. constructor; intros; simpl; try ring. apply Qopp_comp. Defined.

Definition ulp (w : Z) : Q := 1 # Z.to_pos (Z.shiftl 1 w).

(** * Bounded rounding *)
Section Rounded.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.

(* all points of b have norm at most c, and the diameter of b is at most d *)
Definition bounded_by w (b : Bt) (c d : Q) : Prop :=
  0 <= c /\ (forall x : E, inbE w x b -> (`|x| <= inject_Q c)%alg) /\ 0 <= bt_diam w b <= d.

(* the same up to rounding *)
Definition rounded (K : Q) w (b : Bt) (c d : Q) : Prop :=
  bounded_by w b (c + K * (1 + c + d) * ulp w) (d + K * (1 + c + d) * ulp w).
End Rounded.

Section BoundedRounding.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Local Notation real_bounded_by := (bounded_by (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation bounded_by := (bounded_by (CR := CR) (E := E) (Bt := Bt)).

Class BoundedRounding := {
  bt_loss : Q;
  zero_rounded w : (0 <= w)%Z -> rounded bt_loss w (bt_zero w) 0 0;
  one_rounded w : (0 <= w)%Z -> rounded bt_loss w (bt_one w) 1 0;
  add_rounded w (a b : Bt) c1 c2 d1 d2 : (0 <= w)%Z -> bounded_by w a c1 d1 -> bounded_by w b c2 d2 ->
    rounded bt_loss w (bt_add w a b) (c1 + c2) (d1 + d2);
  mul_rounded w (a b : Bt) c1 c2 d1 d2 : (0 <= w)%Z -> bounded_by w a c1 d1 -> bounded_by w b c2 d2 ->
    rounded bt_loss w (bt_mul w a b) (c1 * c2) (c1 * d2 + d1 * c2);
  act_rounded w (a : ball) (b : Bt) c1 c2 d1 d2 : (0 <= w)%Z -> real_bounded_by w a c1 d1 -> bounded_by w b c2 d2 ->
    rounded bt_loss w (bt_act w a b) (c1 * c2) (c1 * d2 + d1 * c2);
  norm_rounded w (b : Bt) c d : (0 <= w)%Z -> bounded_by w b c d ->
    rounded (CR := CR) (E := CRcarrier CR) (Bt := ball) bt_loss w (bt_norm w b) c d;
  widen_rounded w (b : Bt) r c d : (0 <= w)%Z -> (0 <= r)%Z -> bounded_by w b c d ->
    rounded bt_loss w (bt_widen w b r) (c + inject_Z r * ulp w) (d + 2 * (inject_Z r * ulp w)) }.
End BoundedRounding.

Lemma Qmult_le_l' u1 u2 u3 : 0 <= u3 -> u1 <= u2 -> u3 * u1 <= u3 * u2.
Proof. intros. rewrite !(Qmult_comm u3). apply Qmult_le_compat_r; auto. Qed.

Lemma Qmake_mul_p X P : (0 < P)%Z -> Qeq ((X # Z.to_pos P) * inject_Z P) (inject_Z X).
Proof.
  intros H. assert (E : Zpos (Z.to_pos P) = P) by (apply Z2Pos.id; lia). rewrite <- E at 2.
  unfold inject_Z, QArith_base.Qmult, Qeq. cbn [Qnum Qden]. rewrite ?Pos.mul_1_r, ?Pos2Z.inj_mul. nia.
Qed.

Section Ulp.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let p := inject_Z (Z.shiftl 1 w).

Lemma shiftl_pos : (0 < Z.shiftl 1 w)%Z.
Proof. rewrite Z.shiftl_1_l. apply Z.pow_pos_nonneg; lia. Qed.

Lemma p_ge1 : 1 <= p.
Proof. unfold p. change 1 with (inject_Z 1). rewrite <- Zle_Qle. pose proof shiftl_pos. lia. Qed.

Lemma ulp_p : Qeq (ulp w * p) 1.
Proof. apply Qmake_mul_p, shiftl_pos. Qed.

Lemma ulp_bounds : 0 < ulp w <= 1.
Proof. split; [reflexivity|]. unfold ulp, QArith_base.Qle. cbn [Qnum Qden]. lia. Qed.

Lemma size_ulp z : Qeq (z # Z.to_pos (Z.shiftl 1 w)) (inject_Z z * ulp w).
Proof. unfold ulp, Qeq, inject_Z, QArith_base.Qmult. cbn [Qnum Qden]. rewrite Pos.mul_1_l. ring. Qed.

Lemma size_nonneg z : (0 <= z)%Z -> 0 <= z # Z.to_pos (Z.shiftl 1 w).
Proof. intros. unfold QArith_base.Qle. cbn [Qnum Qden]. lia. Qed.

Lemma size_nonneg_inv z : 0 <= z # Z.to_pos (Z.shiftl 1 w) -> (0 <= z)%Z.
Proof. unfold QArith_base.Qle. cbn [Qnum Qden]. lia. Qed.

Lemma round_size z X j c s K : (Z.shiftl 1 w * z <= X + j * Z.shiftl 1 w)%Z -> inject_Z X * ulp w * ulp w <= c ->
  inject_Z j <= K -> 0 <= K -> 0 <= s -> z # Z.to_pos (Z.shiftl 1 w) <= c + K * (1 + s) * ulp w.
Proof.
  intros H Hc Hj K0 s0. rewrite Zle_Qle, inject_Z_plus, !inject_Z_mult in H. fold p in H. rewrite size_ulp.
  destruct ulp_bounds as [u0 _]. pose proof ulp_p as E. set (u := ulp w) in *.
  assert (H' : p * inject_Z z * (u * u) <= (inject_Z X + inject_Z j * p) * (u * u)) by (apply Qmult_le_compat_r; [exact H|nra]).
  assert (E1 : Qeq (p * inject_Z z * (u * u)) (inject_Z z * u)) by (transitivity (inject_Z z * u * (u * p)); [ring|rewrite E; ring]).
  assert (E2 : Qeq ((inject_Z X + inject_Z j * p) * (u * u)) (inject_Z X * u * u + inject_Z j * u))
    by (transitivity (inject_Z X * u * u + inject_Z j * u * (u * p)); [ring|rewrite E; ring]).
  assert (inject_Z j * u <= K * u) by (apply Qmult_le_compat_r; lra).
  assert (0 <= K * s * u) by (repeat apply Qmult_le_0_compat; lra).
  assert (Qeq (K * (1 + s) * u) (K * u + K * s * u)) by ring. lra.
Qed.

Lemma shr_abs x : (Z.shiftl 1 w * Z.abs (shr w x) <= Z.abs x + Z.shiftl 1 w)%Z.
Proof. pose proof (shr_spec w w0 x). destruct (Z.abs_spec (shr w x)) as [[? ->]|[? ->]]; nia. Qed.

Lemma shr_up_lt x : (Z.shiftl 1 w * shr_up w x < x + Z.shiftl 1 w)%Z.
Proof. unfold shr_up. pose proof (shr_spec w w0 (- x)) as H. unfold shr in H. nia. Qed.
End Ulp.

Section RoundedLemmas.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.

Lemma bound_nonneg (x : E) c : (`|x| <= inject_Q c)%alg -> 0 <= c.
Proof. intros Hc. apply (Qle_of (R := CR)). rewrite Q0. exact (le_trans _ _ _ (norm_nonneg x) Hc). Qed.

Lemma bound_weaken (x : E) c c' : (`|x| <= inject_Q c)%alg -> c <= c' -> (`|x| <= inject_Q c')%alg.
Proof. intros Hc L. exact (le_trans _ _ _ Hc (archimedean.Qle _ _ L)). Qed.

Lemma bounded_by_weaken w (b : Bt) c d c' d' : bounded_by w b c d -> c <= c' -> d <= d' -> bounded_by w b c' d'.
Proof.
  intros [c0 [Hc Hd]] Lc Ld. split; [lra|]. split; [|lra].
  intros x Hx. exact (bound_weaken _ _ _ (Hc x Hx) Lc).
Qed.

Lemma rounded_exact K w (b : Bt) c d : 0 <= K -> bounded_by w b c d -> rounded K w b c d.
Proof.
  intros K0 Hb. destruct Hb as [c0 [Hc Hd]] eqn:Eb. clear Eb.
  assert (0 <= K * (1 + c + d) * ulp w) by (repeat apply Qmult_le_0_compat; try lra; discriminate).
  apply (bounded_by_weaken _ _ c d); [exact Hb|lra|lra].
Qed.

Lemma rounded_weaken K w (b : Bt) c d c' d' : 0 <= K -> rounded K w b c d -> c <= c' -> d <= d' -> rounded K w b c' d'.
Proof.
  intros K0 Hb Lc Ld.
  assert (K * (1 + c + d) * ulp w <= K * (1 + c' + d') * ulp w)
    by (apply Qmult_le_compat_r; [apply Qmult_le_l'; lra|discriminate]).
  apply (bounded_by_weaken _ _ _ _ _ _ Hb); lra.
Qed.
End RoundedLemmas.

(* the product of balls with bounds sa, sb for their points and diameters da, db *)
Lemma round_product w (w0 : (0 <= w)%Z) sa sb da db s d : (0 <= sa)%Z -> (0 <= sb)%Z -> (0 <= da)%Z -> (0 <= db)%Z ->
  let P := Z.to_pos (Z.shiftl 1 w) in
  (Z.shiftl 1 w * s <= sa * sb + 8 * Z.shiftl 1 w)%Z ->
  (Z.shiftl 1 w * d <= sa * db + da * sb + 8 * Z.shiftl 1 w)%Z ->
  let C := (sa # P) * (sb # P) in let D := (sa # P) * (db # P) + (da # P) * (sb # P) in
  s # P <= C + 8 * (1 + C + D) * ulp w /\ d # P <= D + 8 * (1 + C + D) * ulp w.
Proof.
  intros Sa Sb Da Db P Hs Hd C D.
  pose proof (size_nonneg w _ Sa). pose proof (size_nonneg w _ Sb). pose proof (size_nonneg w _ Da). pose proof (size_nonneg w _ Db). fold P in H, H0, H1, H2.
  assert (C0 : 0 <= C) by (apply Qmult_le_0_compat; auto).
  assert (0 <= (sa # P) * (db # P)) by (apply Qmult_le_0_compat; auto). assert (0 <= (da # P) * (sb # P)) by (apply Qmult_le_0_compat; auto).
  assert (D0 : 0 <= D) by (unfold D; lra).
  rewrite <- (Qplus_assoc 1).
  split; [apply (round_size w w0 _ _ 8 _ _ _ Hs)|apply (round_size w w0 _ _ 8 _ _ _ Hd)]; try discriminate; try lra;
    unfold C, D, P; rewrite ?inject_Z_plus, ?inject_Z_mult, !(size_ulp w); apply Qle_lteq; right; ring.
Qed.

Lemma size_add w x y : Qeq ((x + y)%Z # Z.to_pos (Z.shiftl 1 w)) ((x # Z.to_pos (Z.shiftl 1 w)) + (y # Z.to_pos (Z.shiftl 1 w))).
Proof. rewrite !size_ulp, inject_Z_plus. ring. Qed.

Lemma size_le w x y : (x <= y)%Z -> x # Z.to_pos (Z.shiftl 1 w) <= y # Z.to_pos (Z.shiftl 1 w).
Proof. intros. unfold QArith_base.Qle. cbn [Qnum Qden]. nia. Qed.

Section RealRounding.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Notation bounded_by := (bounded_by (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation rounded := (rounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).

Lemma real_bounded_by w (b : ball) c d :
  bounded_by w b c d <-> (0 <= e b)%Z /\ sup w b <= c /\ (2 * e b)%Z # Z.to_pos (Z.shiftl 1 w) <= d.
Proof.
  unfold reach.bounded_by, sup. cbn [bt_diam real_ball_ops inbE real_ball_sound]. set (P := Z.to_pos (Z.shiftl 1 w)). split.
  - intros [c0 [Hc [W0 Hd]]]. apply (size_nonneg_inv w) in W0. assert (E0 : (0 <= e b)%Z) by lia.
    split; [exact E0|]. split; [|exact Hd].
    set (z := if Z.leb 0 (m b) then (m b + e b)%Z else (m b - e b)%Z).
    assert (Hz : inb w (inject_Q (z # P) : CRcarrier CR) b).
    { split; [exact E0|]. apply near_inject_Q. fold P. unfold z.
      destruct (Z.leb_spec 0 (m b)); unfold Qabs, QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp; cbn [Qnum Qden]; nia. }
    specialize (Hc _ Hz). change (`|inject_Q (z # P)|)%alg with (abs (inject_Q (z # P) : CRcarrier CR)) in Hc.
    rewrite abs_inject_Q in Hc. apply (Qle_of (R := CR)) in Hc.
    replace (Z.abs (m b) + e b)%Z with (Z.abs z) by (unfold z; destruct (Z.leb_spec 0 (m b)); lia). exact Hc.
  - intros [E0 [Hs Hd]]. pose proof (size_nonneg w (Z.abs (m b) + e b) ltac:(lia)) as S0. fold P in S0.
    split; [lra|]. split; [|split; [apply size_nonneg; lia|exact Hd]].
    intros x [_ N]. apply (le_trans _ _ _ (near_abs _ _ _ N)). apply archimedean.Qle.
    apply (Qle_trans _ _ _ (Qle_refl _)). refine (Qle_trans _ _ _ _ Hs). fold P. unfold Qabs, QArith_base.Qle, QArith_base.Qplus. cbn [Qnum Qden]. nia.
Qed.

Lemma bmul_rounded w a b c1 c2 d1 d2 : (0 <= w)%Z -> bounded_by w a c1 d1 -> bounded_by w b c2 d2 ->
  rounded 8 w (bmul w a b) (c1 * c2) (c1 * d2 + d1 * c2).
Proof.
  intros w0. rewrite !real_bounded_by. unfold sup. intros [Ea [Sa Da]] [Eb [Sb Db]].
  assert (A0 : (0 <= Z.abs (m a) + e a)%Z) by lia. assert (B0 : (0 <= Z.abs (m b) + e b)%Z) by lia.
  pose proof (size_nonneg w _ A0). pose proof (size_nonneg w _ B0).
  pose proof (size_nonneg w (2 * e a) ltac:(lia)). pose proof (size_nonneg w (2 * e b) ltac:(lia)).
  apply (rounded_weaken _ _ _ (((Z.abs (m a) + e a)%Z # Z.to_pos (Z.shiftl 1 w)) * ((Z.abs (m b) + e b)%Z # Z.to_pos (Z.shiftl 1 w)))
    (((Z.abs (m a) + e a)%Z # Z.to_pos (Z.shiftl 1 w)) * ((2 * e b)%Z # Z.to_pos (Z.shiftl 1 w))
      + ((2 * e a)%Z # Z.to_pos (Z.shiftl 1 w)) * ((Z.abs (m b) + e b)%Z # Z.to_pos (Z.shiftl 1 w)))); [discriminate| | |].
  - set (X := (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)%Z). assert (X0 : (0 <= X)%Z) by (unfold X; nia).
    pose proof (shr_up_spec w w0 X). pose proof (shr_up_lt w w0 X). pose proof (shr_abs w w0 (m a * m b)) as Hs. pose proof (shiftl_pos w w0).
    rewrite Z.abs_mul in Hs. unfold reach.rounded. rewrite real_bounded_by. unfold sup. cbn [m e bmul]. fold X.
    split; [nia|]. apply (round_product w w0 _ _ _ _ _ _ A0 B0); [lia|lia| |]; unfold X in *; nia.
  - apply Qmult_le_compat_nonneg; split; auto.
  - apply Qplus_le_compat; apply Qmult_le_compat_nonneg; split; auto.
Qed.

#[global] Instance real_rounding : BoundedRounding (CR := CR) (E := CRcarrier CR) (Bt := ball).
Proof.
  refine {| bt_loss := 8 |}; cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen real_ball_ops].
  - intros w w0. apply rounded_exact; [discriminate|]. apply real_bounded_by. repeat split; discriminate.
  - intros w w0. apply rounded_exact; [discriminate|]. apply real_bounded_by. split; [discriminate|]. split; [|discriminate].
    unfold sup. cbn [bone m e]. rewrite Z.abs_eq, Z.add_0_r by (pose proof (shiftl_pos w w0); lia).
    rewrite size_ulp, Qmult_comm, ulp_p by auto. apply Qle_refl.
  - intros w a b c1 c2 d1 d2 w0. rewrite !real_bounded_by. unfold sup. intros [Ea [Sa Da]] [Eb [Sb Db]].
    apply rounded_exact; [discriminate|]. apply real_bounded_by. unfold sup. cbn [badd m e]. split; [lia|]. split.
    + apply (Qle_trans _ (((Z.abs (m a) + e a) + (Z.abs (m b) + e b))%Z # Z.to_pos (Z.shiftl 1 w))); [apply size_le; lia|rewrite size_add; lra].
    + rewrite Z.mul_add_distr_l, size_add. lra.
  - intros w a b c1 c2 d1 d2 w0. apply bmul_rounded, w0.
  - intros w a b c1 c2 d1 d2 w0. apply bmul_rounded, w0.
  - intros w b c d w0 Hb. apply rounded_exact; [discriminate|]. rewrite real_bounded_by in Hb |- *.
    unfold sup in *. cbn [babs m e]. rewrite Z.abs_idemp. exact Hb.
  - intros w b r c d w0 r0. rewrite real_bounded_by. unfold sup. intros [Eb [Sb Db]].
    apply rounded_exact; [discriminate|]. apply real_bounded_by. unfold sup. cbn [m e]. split; [lia|].
    rewrite Z.add_assoc, Z.mul_add_distr_l, !size_add, (size_ulp w r), (size_ulp w (2 * r)), inject_Z_mult. change (inject_Z 2) with 2.
    rewrite size_add in Sb. split; lra.
Defined.
End RealRounding.

(** * Bounds of balls *)
Record maj := Maj { mc : Q; mr : Q; mu : Q }.

#[global] Instance maj_setoid : Setoid maj.
Proof. exists (@eq maj). split; auto. intros a b c -> ->; auto. Defined.

Section MajOps.
Variable K : Q.

Definition maj_round x := Maj (mc x) (mr x) (mu x + K * (1 + mc x + mr x + 2 * mu x)).
Definition maj_add a b := maj_round (Maj (mc a + mc b) (mr a + mr b) (mu a + mu b)).
Definition maj_mul a b := maj_round (Maj (mc a * mc b) (mc a * mr b + mr a * mc b + mr a * mr b)
  (2 * (mu a * (mc b + mr b) + (mc a + mr a) * mu b) + 3 * (mu a * mu b))).
Definition maj_max a b := Maj (Qmax (mc a) (mc b) + Qmax (mr a) (mr b)) (Qmax (mr a) (mr b)) (2 * Qmax (mu a) (mu b)).
Definition cst (a : Q) := maj_round (Maj a 0 0).

Definition maj_rawRing : @RawRing maj _ :=
  {| zero := cst 0; one := cst 1; add := maj_add; mul := maj_mul |}.
Definition maj_rawRingWithOpp : @RawRingWithOpp maj _ maj_rawRing := {| opp := fun a => a |}.
(* inv_approx and upper are not used by the balls *)
Definition maj_rawFieldOps : @RawFieldOps maj _ _ maj_rawRingWithOpp :=
  {| inject_Q := fun q => cst (Qabs q); abs := maj_round; max := maj_max;
     inv_approx := fun a => a; upper := fun _ => O |}.
End MajOps.

Section BoundedDef.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.

(* the bound x holds for a ball b that is computed from balls of diameter at most r *)
Definition bounded w (r : Q) (b : Bt) (x : maj) : Prop :=
  (0 <= mc x /\ 0 <= mr x /\ 0 <= mu x) /\ bounded_by w b (mc x + mu x * ulp w) (mr x * r + mu x * ulp w).

Lemma bounded_round K w r k (b : Bt) c d x : 0 <= r <= 1 -> 0 <= K -> rounded k w b c d -> k <= K -> 0 <= c -> 0 <= d ->
  0 <= mc x -> 0 <= mr x -> 0 <= mu x -> c <= mc x + mu x * ulp w -> d <= mr x * r + mu x * ulp w -> bounded w r b (maj_round K x).
Proof.
  intros [r0 r1] K0 Rb Hk ? ? ? ? ? Hc Hd. pose proof (ulp_bounds w) as [u0 u1].
  assert (mu x * ulp w <= mu x * 1) by (apply Qmult_le_l'; lra).
  assert (mr x * r <= mr x * 1) by (apply Qmult_le_l'; lra).
  assert (E1 : k * (1 + c + d) <= K * (1 + mc x + mr x + 2 * mu x)).
  { apply (Qle_trans _ (K * (1 + c + d))); [apply Qmult_le_compat_r; lra|apply Qmult_le_l'; lra]. }
  assert (k * (1 + c + d) * ulp w <= K * (1 + mc x + mr x + 2 * mu x) * ulp w) by (apply Qmult_le_compat_r; lra).
  assert (0 <= K * (1 + mc x + mr x + 2 * mu x)) by (apply Qmult_le_0_compat; lra).
  unfold bounded, maj_round. cbn [mc mr mu]. split; [lra|].
  apply (bounded_by_weaken _ _ _ _ _ _ Rb); rewrite Qmult_plus_distr_l; lra.
Qed.

Lemma bounded_input w r (b : Bt) c : bounded_by w b c r -> bounded w r b (Maj c 1 0).
Proof.
  intros Hb. pose proof (proj1 Hb). split; [cbn [mc mr mu]; lra|].
  apply (bounded_by_weaken _ _ _ _ _ _ Hb); cbn [mc mr mu]; lra.
Qed.

Lemma bounded_const K w r (b : Bt) c : 0 <= K -> 0 <= c -> rounded K w b c 0 -> bounded w r b (cst K c).
Proof.
  intros K0 c0 Hb. assert (0 <= K * (1 + c + 0 + 2 * 0)) by (apply Qmult_le_0_compat; lra).
  split; [cbn [cst maj_round mc mr mu]; lra|]. apply (bounded_by_weaken _ _ _ _ _ _ Hb); cbn [cst maj_round mc mr mu]; apply Qle_lteq; right; ring.
Qed.
End BoundedDef.

Section Bounded.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)}.
Local Notation loss := (bt_loss (CR := CR) (E := E) (Bt := Bt)).
Local Notation bounded := (bounded (CR := CR) (E := E) (Bt := Bt)).
Local Notation real_bounded := (reach.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Variable K : Q.
Hypothesis HK : Qabs loss <= K.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Variable r : Q.
Hypothesis r01 : 0 <= r <= 1.

Lemma loss_le : loss <= K /\ 0 <= K.
Proof. pose proof (Qle_Qabs loss). pose proof (Qabs_nonneg loss). lra. Qed.

Lemma mul_bound u a1 a2 d1 d2 k1 k2 M1 M2 E1 E2 : 0 <= u -> u <= 1 -> 0 <= a1 -> 0 <= a2 -> 0 <= d1 -> 0 <= d2 ->
  0 <= k1 -> 0 <= k2 -> 0 <= M1 -> 0 <= M2 -> 0 <= E1 -> 0 <= E2 ->
  M1 <= a1 + k1 * u -> M2 <= a2 + k2 * u -> E1 <= d1 + k1 * u -> E2 <= d2 + k2 * u ->
  let k := 2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) in
  M1 * M2 <= a1 * a2 + k * u /\ M1 * E2 + E1 * M2 + E1 * E2 <= a1 * d2 + d1 * a2 + d1 * d2 + k * u.
Proof.
  intros. assert (G0 : M1 * M2 <= (a1 + k1 * u) * (a2 + k2 * u)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G1 : M1 * E2 <= (a1 + k1 * u) * (d2 + k2 * u)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G2 : E1 * M2 <= (d1 + k1 * u) * (a2 + k2 * u)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G3 : E1 * E2 <= (d1 + k1 * u) * (d2 + k2 * u)) by (apply Qmult_le_compat_nonneg; lra).
  assert (0 <= k1 * u) by nra. assert (0 <= k2 * u) by nra.
  assert (U : k1 * u * (k2 * u) <= k1 * k2 * u) by (assert (0 <= k1 * k2 * u) by (repeat apply Qmult_le_0_compat; auto); nra).
  assert (0 <= k1 * k2 * u) by (repeat apply Qmult_le_0_compat; auto).
  assert (0 <= k1 * u * a2) by (apply Qmult_le_0_compat; auto). assert (0 <= k1 * u * d2) by (apply Qmult_le_0_compat; auto).
  assert (0 <= k2 * u * a1) by (apply Qmult_le_0_compat; auto). assert (0 <= k2 * u * d1) by (apply Qmult_le_0_compat; auto).
  unfold k. split; lra.
Qed.

Lemma bE_zero : bounded w r (bt_zero w) (cst K 0).
Proof. apply (bounded_round _ _ _ _ _ _ _ _ r01 (proj2 loss_le) (zero_rounded w w0)); cbn [mc mr mu]; try apply loss_le; lra. Qed.

Lemma bE_one : bounded w r (bt_one w) (cst K 1).
Proof. apply (bounded_round _ _ _ _ _ _ _ _ r01 (proj2 loss_le) (one_rounded w w0)); cbn [mc mr mu]; try apply loss_le; lra. Qed.

Lemma maj_sums_nonneg x : 0 <= mc x /\ 0 <= mr x /\ 0 <= mu x -> 0 <= mc x + mu x * ulp w /\ 0 <= mr x * r + mu x * ulp w.
Proof.
  intros [? [? ?]]. assert (0 <= mu x * ulp w) by (apply Qmult_le_0_compat; [auto|discriminate]).
  assert (0 <= mr x * r) by (apply Qmult_le_0_compat; tauto). lra.
Qed.

Lemma bE_add (a b : Bt) x y : bounded w r a x -> bounded w r b y -> bounded w r (bt_add w a b) (maj_add K x y).
Proof.
  intros [Nx Ha] [Ny Hb]. pose proof (maj_sums_nonneg x Nx). pose proof (maj_sums_nonneg y Ny).
  apply (bounded_round _ _ _ _ _ _ _ _ r01 (proj2 loss_le) (add_rounded w a b _ _ _ _ w0 Ha Hb)); cbn [mc mr mu]; try apply loss_le; lra.
Qed.

Lemma prod_bounded (z : Bt) x y : let ca := mc x + mu x * ulp w in let cb := mc y + mu y * ulp w in
  let da := mr x * r + mu x * ulp w in let db := mr y * r + mu y * ulp w in
  0 <= mc x /\ 0 <= mr x /\ 0 <= mu x -> 0 <= mc y /\ 0 <= mr y /\ 0 <= mu y ->
  rounded loss w z (ca * cb) (ca * db + da * cb) -> bounded w r z (maj_mul K x y).
Proof.
  intros ca cb da db Nx Ny Hz. pose proof (ulp_bounds w) as [u0 u1]. destruct r01 as [r0 r1].
  destruct (maj_sums_nonneg x Nx) as [Ca Da]. destruct (maj_sums_nonneg y Ny) as [Cb Db]. fold ca da cb db in Ca, Da, Cb, Db.
  destruct Nx as [? [? ?]]. destruct Ny as [? [? ?]].
  assert (Rx : 0 <= mr x * r <= mr x) by (split; [apply Qmult_le_0_compat; auto|rewrite <- (Qmult_1_r (mr x)) at 2; apply Qmult_le_l'; auto]).
  assert (Ry : 0 <= mr y * r <= mr y) by (split; [apply Qmult_le_0_compat; auto|rewrite <- (Qmult_1_r (mr y)) at 2; apply Qmult_le_l'; auto]).
  destruct (mul_bound (ulp w) (mc x) (mc y) (mr x * r) (mr y * r) (mu x) (mu y) ca cb da db (Qlt_le_weak _ _ u0) u1
    ltac:(auto) ltac:(auto) (proj1 Rx) (proj1 Ry) ltac:(auto) ltac:(auto) Ca Cb Da Db (Qle_refl _) (Qle_refl _) (Qle_refl _) (Qle_refl _)) as [M1 M2].
  assert (0 <= da * db) by (apply Qmult_le_0_compat; auto).
  assert (T1 : mr x * r * (mr y * r) <= mr x * (mr y * r)) by (apply Qmult_le_compat_r; tauto).
  assert (T2 : (2 * (mu x * (mc y + mr y * r) + (mc x + mr x * r) * mu y) + 3 * (mu x * mu y)) * ulp w <=
               (2 * (mu x * (mc y + mr y) + (mc x + mr x) * mu y) + 3 * (mu x * mu y)) * ulp w).
  { apply Qmult_le_compat_r; [|lra]. assert (mu x * (mc y + mr y * r) <= mu x * (mc y + mr y)) by (apply Qmult_le_l'; lra).
    assert ((mc x + mr x * r) * mu y <= (mc x + mr x) * mu y) by (apply Qmult_le_compat_r; lra). lra. }
  assert (N : forall s t, 0 <= s -> 0 <= t -> 0 <= s + t) by (intros; lra).
  apply (bounded_round _ _ _ _ _ _ _ _ r01 (proj2 loss_le) Hz); cbn [mc mr mu]; try apply loss_le; auto; try lra;
    repeat (apply N || apply Qmult_le_0_compat); auto; discriminate.
Qed.

Lemma bE_mul (a b : Bt) x y : bounded w r a x -> bounded w r b y -> bounded w r (bt_mul w a b) (maj_mul K x y).
Proof. intros [Nx Ha] [Ny Hb]. apply (prod_bounded _ _ _ Nx Ny). apply mul_rounded; auto. Qed.

Lemma bE_act (a : ball) (b : Bt) x y : real_bounded w r a x -> bounded w r b y -> bounded w r (bt_act w a b) (maj_mul K x y).
Proof. intros [Nx Ha] [Ny Hb]. apply (prod_bounded _ _ _ Nx Ny). apply act_rounded; auto. Qed.

Lemma bE_norm (b : Bt) x : bounded w r b x -> real_bounded w r (bt_norm w b) (maj_round K x).
Proof.
  intros [Nx Hb]. pose proof (maj_sums_nonneg x Nx).
  apply (bounded_round _ _ _ _ _ _ _ _ r01 (proj2 loss_le) (norm_rounded w b _ _ w0 Hb)); try apply loss_le; auto; try apply Qle_refl; tauto.
Qed.
End Bounded.

Section BoundedReal.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Notation bounded := (bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Variable K : Q.
Hypothesis K8 : 8 <= K.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Variable r : Q.
Hypothesis r01 : 0 <= r <= 1.

Lemma real_loss : Qabs (bt_loss (CR := CR) (E := CRcarrier CR) (Bt := ball)) <= K.
Proof. exact K8. Qed.

Lemma bounded_max (a b : ball) x y : bounded w r a x -> bounded w r b y -> bounded w r (bmax a b) (maj_max x y).
Proof.
  intros [[? [? ?]] Ha] [[? [? ?]] Hb]. unfold reach.bounded, maj_max; cbn [mc mr mu].
  rewrite real_bounded_by in Ha, Hb |- *. destruct Ha as [Ea [Sa Da]]. destruct Hb as [Eb [Sb Db]].
  pose proof (ulp_bounds w) as [u0 _].
  assert (M : forall s t s' t' : Q, s <= s' -> t <= t' -> s + t * ulp w <= s' + t' * ulp w)
    by (intros; assert (t * ulp w <= t' * ulp w) by (apply Qmult_le_compat_r; lra); lra).
  pose proof (Q.le_max_l (mc x) (mc y)). pose proof (Q.le_max_r (mc x) (mc y)).
  pose proof (Q.le_max_l (mr x) (mr y)). pose proof (Q.le_max_r (mr x) (mr y)).
  pose proof (Q.le_max_l (mu x) (mu y)). pose proof (Q.le_max_r (mu x) (mu y)).
  set (C := Qmax (mc x) (mc y)) in *. set (D0 := Qmax (mr x) (mr y)) in *. set (U := Qmax (mu x) (mu y)) in *.
  assert (mr x * r <= D0 * r) by (apply Qmult_le_compat_r; tauto). assert (mr y * r <= D0 * r) by (apply Qmult_le_compat_r; tauto).
  assert (0 <= mr x * r) by (apply Qmult_le_0_compat; tauto). assert (D0 * r <= D0 * 1) by (apply Qmult_le_l'; lra).
   set (D := D0 * r) in *.
  assert (Sa' : sup w a <= C + U * ulp w) by (apply (Qle_trans _ _ _ Sa), M; auto).
  assert (Sb' : sup w b <= C + U * ulp w) by (apply (Qle_trans _ _ _ Sb), M; auto).
  assert (Da' : (2 * e a)%Z # Z.to_pos (Z.shiftl 1 w) <= D + U * ulp w) by (apply (Qle_trans _ _ _ Da), M; auto).
  assert (Db' : (2 * e b)%Z # Z.to_pos (Z.shiftl 1 w) <= D + U * ulp w) by (apply (Qle_trans _ _ _ Db), M; auto).
  assert (U0 : 0 <= U * ulp w) by (apply Qmult_le_0_compat; lra).
  assert (Dm : (2 * Z.max (e a) (e b))%Z # Z.to_pos (Z.shiftl 1 w) <= D + U * ulp w)
    by (destruct (Z.max_spec (e a) (e b)) as [[_ ->]|[_ ->]]; auto).
  split; [lra|]. unfold sup in *. cbn [bmax m e]. split; [lia|]. split; [|lra].
  assert (Sm : (Z.abs (Z.max (m a) (m b)))%Z # Z.to_pos (Z.shiftl 1 w) <= C + U * ulp w).
  { destruct (Z.max_spec (m a) (m b)) as [[_ ->]|[_ ->]]; [apply (Qle_trans _ ((Z.abs (m b) + e b)%Z # Z.to_pos (Z.shiftl 1 w))); [apply size_le; lia|exact Sb']
      |apply (Qle_trans _ ((Z.abs (m a) + e a)%Z # Z.to_pos (Z.shiftl 1 w))); [apply size_le; lia|exact Sa']]. }
  apply (Qle_trans _ ((Z.abs (Z.max (m a) (m b)) + 2 * Z.max (e a) (e b))%Z # Z.to_pos (Z.shiftl 1 w))); [apply size_le; lia|rewrite size_add; lra].
Qed.

Lemma of_Q_rounded q : rounded (CR := CR) (E := CRcarrier CR) (Bt := ball) 8 w (of_Q w q) (Qabs q) 0.
Proof.
  pose proof (Qabs_nonneg q) as A0. pose proof (p_ge1 w w0). pose proof (ulp_p w w0) as E. pose proof (ulp_bounds w) as [u0 _].
  assert (0 <= Qabs q * ulp w) by (apply Qmult_le_0_compat; lra).
  unfold rounded. rewrite real_bounded_by. unfold sup. cbn [of_Q m e]. rewrite !(size_ulp w), inject_Z_plus.
  change (inject_Z 1) with 1. change (inject_Z (2 * 1)) with 2. split; [discriminate|]. split; [|lra].
  pose proof (Qfloor_le (q * inject_Z (Z.shiftl 1 w))) as F1. pose proof (Qlt_floor (q * inject_Z (Z.shiftl 1 w))) as F2.
  set (f := Qfloor _) in *. set (p := inject_Z (Z.shiftl 1 w)) in *. rewrite inject_Z_plus in F2. change (inject_Z 1) with 1 in F2.
  change (inject_Z (Z.abs f)) with (Qabs (inject_Z f)).
  assert (B : Qabs (inject_Z f) <= Qabs q * p + 1).
  { apply Qabs_Qle_condition. destruct (Qlt_le_dec q 0) as [L|L]; [rewrite Qabs_neg by lra|rewrite Qabs_pos by lra]; split; nra. }
  assert (Qabs (inject_Z f) * ulp w <= (Qabs q * p + 1) * ulp w) by (apply Qmult_le_compat_r; lra).
  assert (Qeq ((Qabs q * p + 1) * ulp w) (Qabs q + ulp w)) by (transitivity (Qabs q * (ulp w * p) + ulp w); [ring|rewrite E; ring]).
  lra.
Qed.

Lemma sup_bounded b x : bounded w r b x -> sup w b <= mc x + mr x + 2 * mu x.
Proof.
  intros [[? [? ?]] Hb]. rewrite real_bounded_by in Hb. destruct Hb as [_ [S _]]. pose proof (ulp_bounds w) as [u0 u1].
  assert (mu x * ulp w <= mu x * 1) by (apply Qmult_le_l'; lra).
  assert (mr x * r <= mr x * 1) by (apply Qmult_le_l'; tauto). lra.
Qed.
End BoundedReal.

Section Exact.
Variable K : Q.
#[local] Instance maj_ring1 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp1 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops1 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.
Definition center_rel (x : maj) (q : Q) := mc x == q.
Definition center_radius_rel (x : maj) (q : Q) := mc x + mr x == q.

Lemma center_rel_ops : center_rel zero zero /\ center_rel one one /\
  (forall a b a' b', center_rel a b -> center_rel a' b' -> center_rel (add a a') (add b b')) /\
  (forall a b a' b', center_rel a b -> center_rel a' b' -> center_rel (mul a a') (mul b b')) /\
  (forall q, 0 <= q -> center_rel (inject_Q q) (inject_Q q)).
Proof.
  unfold center_rel; simpl; repeat split; try reflexivity; intros.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - apply Qabs_pos; auto.
Qed.

Lemma center_radius_rel_ops : center_radius_rel zero zero /\ center_radius_rel one one /\
  (forall a b a' b', center_radius_rel a b -> center_radius_rel a' b' -> center_radius_rel (add a a') (add b b')) /\
  (forall a b a' b', center_radius_rel a b -> center_radius_rel a' b' -> center_radius_rel (mul a a') (mul b b')) /\
  (forall q, 0 <= q -> center_radius_rel (inject_Q q) (inject_Q q)).
Proof.
  unfold center_radius_rel; simpl; repeat split; try reflexivity; intros.
  - rewrite <- H, <- H0; ring.
  - rewrite <- H, <- H0; ring.
  - rewrite Qabs_pos; auto; ring.
Qed.
End Exact.

Lemma mrel_map_l {X Y Z} (R : X -> Y -> Prop) (S : Z -> X -> Prop) (f : X -> Z) n p q :
  (forall a b, R a b -> S (f a) a) -> mrel R n p q -> mrel S n (mpoly_map f p) p.
Proof. intros G. revert p q. induction n; simpl; [eauto|]. intros p q F. induction F; constructor; eauto. Qed.

Definition cvec {T} (n : nat) (x : T) : @tuple n T := proj1_sig (seq_to_tuple (def := x) (fun _ => x) n).

Lemma cvec_nth {T} n (x : T) i a : (i < n)%nat -> tuple_nth i (cvec n x) a = x.
Proof.
  intros Hi. unfold cvec. destruct (seq_to_tuple _ _) as [t Tt]. cbn [proj1_sig].
  rewrite (tuple_nth_indep t i a x) by auto. apply Tt; auto.
Qed.

Lemma cvec_trel {X Y} (R : X -> Y -> Prop) n x y : R x y -> trel R (cvec n x) (cvec n y).
Proof.
  intros H i Hi a b. unfold cvec. destruct (seq_to_tuple _ _) as [t T]. destruct (seq_to_tuple _ _) as [t' T'].
  cbn [proj1_sig]. rewrite (tuple_nth_indep t i a x), (tuple_nth_indep t' i b y), T, T'; auto.
Qed.

(** * Evaluating a polynomial on balls *)
Section EvalBounded.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NA : NormedAlgebra (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)}.
Local Notation bounded := (bounded (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation loss := (bt_loss (CR := CR) (E := Ev) (Bt := Bt)).
#[local] Existing Instance bt_setoid.
Local Notation bounded_by := (bounded_by (CR := CR) (E := Ev) (Bt := Bt)).
Variable K : Q.
Hypothesis HK : Qabs loss <= K.
#[local] Instance maj_ring5 : @RawRing maj _ := maj_rawRing K.
Variable d : nat.

(* b encloses a coefficient of norm at most a, and its diameter is at most a constant times 2^-w *)
Definition const_rel w (a : Q) (b : Bt) := 0 <= a /\ rounded (CR := CR) (E := Ev) K w b a 0.

(* p bounds the norms of the coefficients of a polynomial. On balls with points of norm at most R
   and diameters at most r, its value has norm at most eval_bound, and diameter at most
   eval_growth r + eval_rounding 2^-w. *)
Definition eval_at (p : @mpoly Q (S d)) (x : Q) : Q := eval_tuple p (cvec (S d) x).
Definition eval_growth p R := eval_at p (R + 1) - eval_at p R.
Definition eval_rounding p R := mu (eval_tuple (mpoly_map (cst K) p) (cvec (S d) (Maj R 1 0))).
Definition eval_bound p R := eval_at p R + eval_rounding p R.

Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
#[local] Instance ev_bt_ring : @RawRing Bt _ := bt_rawRing w.

Lemma eval_bounded p (pb : @mpoly Bt (S d)) (y : @tuple (S d) Bt) R r : mrel (const_rel w) (S d) p pb -> 0 <= r <= 1 ->
  (forall i, (i < S d)%nat -> bounded_by w (tuple_nth i y (bt_zero w)) R r) ->
  (0 <= eval_bound p R /\ 0 <= eval_growth p R /\ 0 <= eval_rounding p R) /\
  bounded_by w (eval_tuple pb y) (eval_bound p R) (eval_growth p R * r + eval_rounding p R * ulp w).
Proof.
  intros Hp [r0 r1] Hy. pose proof (loss_le K HK) as [_ K0].
  assert (R0 : 0 <= R) by exact (proj1 (Hy 0%nat ltac:(lia))).
  set (U := eval_tuple (mpoly_map (cst K) p) (cvec (S d) (Maj R 1 0))).
  assert (BU : bounded w r (eval_tuple pb y) U).
  { apply (eval_tuple_rel (bounded w r)); [apply bE_zero; auto|apply bE_one; auto|intros; apply bE_add; auto|intros; apply bE_mul; auto| |].
    - apply (mrel_map (const_rel w)); [intros a b [Ha Hb]; apply bounded_const; auto|exact Hp].
    - intros i Hi a b. rewrite (tuple_nth_indep y i a (bt_zero w)), cvec_nth by auto. apply bounded_input, Hy, Hi. }
  assert (C : center_rel U (eval_at p R)).
  { destruct (center_rel_ops K) as [C0 [C1 [Ca [Cm _]]]]. apply (eval_tuple_rel center_rel); auto; [|apply cvec_trel; reflexivity].
    apply (mrel_map_l (const_rel w) _ _ _ _ pb); [|exact Hp]. intros; reflexivity. }
  assert (D : center_radius_rel U (eval_at p (R + 1))).
  { destruct (center_radius_rel_ops K) as [C0 [C1 [Ca [Cm _]]]]. apply (eval_tuple_rel center_radius_rel); auto; [|apply cvec_trel; reflexivity].
    apply (mrel_map_l (const_rel w) _ _ _ _ pb); [|exact Hp]. intros; unfold center_radius_rel, cst, maj_round; cbn [mc mr]; ring. }
  unfold center_rel in C. unfold center_radius_rel in D. destruct BU as [[U0 [U1 U2]] BU].
  assert (Eg : Qeq (eval_growth p R) (mr U)) by (unfold eval_growth; rewrite <- C, <- D; ring).
  assert (Er : Qeq (eval_growth p R * r) (mr U * r)) by (rewrite Eg; ring).
  unfold eval_bound. change (eval_rounding p R) with (mu U). pose proof (ulp_bounds w) as [u0 u1].
  assert (mu U * ulp w <= mu U * 1) by (apply Qmult_le_l'; lra).
  split; [lra|]. apply (bounded_by_weaken _ _ _ _ _ _ BU); lra.
Qed.
End EvalBounded.

(** * The diameter after evaluating a Taylor polynomial *)
Section TaylorDiameter.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NA : NormedAlgebra (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)}.
Local Notation bounded := (bounded (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation real_bounded := (reach.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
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

Variable d : nat.
Variables (L : list (@mpoly Q (S d))) (Lb : list (@mpoly Bt (S d))).
Hypothesis HL : Forall2 (mrel (const_rel (CR := CR) (Ev := Ev) (Bt := Bt) K w) (S d)) L Lb.
Variables (y : @tuple (S d) Bt) (M rho : Q) (s : Z).
Hypotheses (rho0 : 0 <= rho) (rho1 : rho <= 1) (s0 : (0 <= s)%Z) (sw : (s <= w)%Z).
Hypothesis Hy : forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M rho.

Let h := Qmake 1 (Z.to_pos (Z.shiftl 1 s)).
(* the bounds of eval_bounded for the value of p *)
Definition eval_maj p := Maj (eval_bound K d p M) (eval_growth d p M) (eval_rounding K d p M).

(* the bounds for the Taylor polynomial at h <= 1 *)
Definition taylor_maj h' := match rev L with
  | nil => zero
  | p0 :: ps => maj_add K (eval_maj p0) (maj_mul K (Maj h' 0 0) (eval_poly (map eval_maj ps) (Maj 1 0 0)))
  end.
Definition taylor_unit := taylor_maj 1.
(* the rounding errors in units of 2^-w, where the widening is by at most v *)
Definition taylor_round v := mu taylor_unit + K * (1 + 3 * v + mc taylor_unit + mr taylor_unit + 2 * mu taylor_unit).

Lemma bounded_h h' : h <= h' -> real_bounded w rho (B (Z.shiftl 1 (w - s)) 0) (Maj h' 0 0).
Proof.
  intros Hh. assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia). unfold reach.bounded. rewrite real_bounded_by. unfold sup. cbn [m e mc mr mu]. rewrite !Z.shiftl_1_l.
  assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia). assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
  assert (E : (2 ^ w = 2 ^ (w - s) * 2 ^ s)%Z) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Z0 : Qeq (0 # Z.to_pos (2 ^ w)) 0) by reflexivity.
  split; [repeat split; try lra; try discriminate|]. split; [discriminate|]. change (2 * 0)%Z with 0%Z. split; [|lra].
  rewrite Z.abs_eq, Z.add_0_r by (try (rewrite Z.add_0_r); apply Z.pow_nonneg; lia).
  assert (Eh : Qeq (2 ^ (w - s) # Z.to_pos (2 ^ w)) (1 # Z.to_pos (2 ^ s))) by (unfold Qeq; cbn [Qnum Qden]; rewrite !Z2Pos.id by lia; lia).
  rewrite Eh. fold h. rewrite <- (Z.shiftl_1_l s). fold h. lra.
Qed.

Definition taylor_ball := taylor_value_with (bt_act w) (fun _ c => c) Lb y (B (Z.shiftl 1 (w - s)) 0).

(* the coefficient of order 0 is y_i *)
Lemma taylor_diam p0 ps v V' : rev L = p0 :: ps -> eval_growth d p0 M == 1 -> (0 <= v)%Z -> inject_Z v * ulp w <= V' ->
  diam w (bt_widen w taylor_ball v) <=
  (1 + mr taylor_unit * h) * rho + 2 * (inject_Z v * ulp w) + taylor_round V' * ulp w.
Proof.
  intros RL Hg v0 v2. assert (K0 : 0 <= K) by lra. pose proof (real_loss (CR := CR) K K8) as KR.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  assert (h1 : h <= 1) by (unfold h, QArith_base.Qle; cbn [Qnum Qden]; lia).
  assert (HR : Forall2 (mrel (const_rel (CR := CR) (Ev := Ev) (Bt := Bt) K w) (S d)) (rev L) (rev Lb)).
  { clear -HL. induction HL; cbn [rev]; [constructor|]. apply Forall2_app; auto. }
  assert (Ev' := fun p pb Hp => eval_bounded K HK d w w0 p pb y M rho Hp (conj rho0 rho1) Hy).
  assert (Bp : forall p pb, mrel (const_rel (CR := CR) (Ev := Ev) (Bt := Bt) K w) (S d) p pb -> bounded w rho (eval_tuple pb y) (eval_maj p)).
  { intros p pb Hp. destruct (Ev' p pb Hp) as [[B0 [G0 E0]] Hb]. split; [auto|].
    assert (0 <= eval_rounding K d p M * ulp w) by (apply Qmult_le_0_compat; [exact E0|discriminate]).
    apply (bounded_by_weaken _ _ _ _ _ _ Hb); cbn [eval_maj mc mr mu]; lra. }
  set (X := taylor_maj h). set (V := taylor_unit).
  assert (BX : bounded w rho taylor_ball X /\ mr X <= 1 + mr V * h /\ mc X <= mc V /\ mr X <= mr V /\ mu X <= mu V).
  { unfold taylor_ball, taylor_value_with, taylor_coeffs_with, rev', X, V, taylor_unit, taylor_maj. rewrite <- rev_alt, <- map_rev, scale_coeffs_id.
    rewrite RL in *. inversion HR as [|? pb ? lb Hp HR' EL1 EL]; subst.
    pose (vb := fun l => eval_poly_act (bt_act w) (map (fun q : @mpoly Bt (S d) => eval_tuple q y) l) (B (Z.shiftl 1 (w - s)) 0)).
    match goal with |- reach.bounded _ _ ?t _ /\ _ => replace t with (vb (pb :: lb)) by exact (f_equal vb EL) end. unfold vb. cbn [map].
    assert (BT : bounded w rho (eval_poly_act (bt_act w) (map (fun q => eval_tuple q y) lb) (B (Z.shiftl 1 (w - s)) 0)) (eval_poly (map eval_maj ps) (Maj 1 0 0))).
    { apply (eval_poly_act_rel (bounded w rho) (real_bounded w rho) (bt_act w) mul); [apply bE_zero; auto|intros; apply bE_add; auto|intros; apply bE_act; auto| |apply bounded_h, h1].
      clear -HR' Bp. induction HR'; cbn [map]; constructor; auto. }
    set (U := eval_poly (map eval_maj ps) (Maj 1 0 0)) in *. split.
    - apply bE_add; auto. apply bE_act; auto. apply bounded_h, Qle_refl.
    - destruct BT as [[U0 [U1 U2]] _]. destruct (Bp p0 pb Hp) as [[P0 [P1 P2]] _]. cbn [maj_add maj_mul maj_round mc mr mu eval_maj] in *.
      assert (M' : forall t, 0 <= t -> 0 <= h * t <= t) by (intros t t0; split; [apply Qmult_le_0_compat; auto|rewrite <- (Qmult_1_l t) at 2; apply Qmult_le_compat_r; auto]).
      pose proof (M' _ U0). pose proof (M' _ U1). pose proof (M' _ U2). rewrite Hg.
      set (gb := eval_bound K d p0 M) in *. set (ge := eval_rounding K d p0 M) in *. clearbody gb ge U.
      assert (E1 : 2 * (0 * (mc U + mr U) + (h + 0) * mu U) + 3 * (0 * mu U) <= 2 * (0 * (mc U + mr U) + (1 + 0) * mu U) + 3 * (0 * mu U)) by lra.
      set (z1 := 2 * (0 * (mc U + mr U) + (h + 0) * mu U) + 3 * (0 * mu U)) in *.
      set (z2 := 2 * (0 * (mc U + mr U) + (1 + 0) * mu U) + 3 * (0 * mu U)) in *.
      assert (E2 : K * (1 + h * mc U + (h * mr U + 0 * mc U + 0 * mr U) + 2 * z1) <= K * (1 + 1 * mc U + (1 * mr U + 0 * mc U + 0 * mr U) + 2 * z2)) by (apply Qmult_le_l'; lra).
      set (z3 := K * (1 + h * mc U + _ + _)) in *. set (z4 := K * (1 + 1 * mc U + _ + _)) in *.
      split; [assert (Qeq ((1 + (1 * mr U + 0 * mc U + 0 * mr U)) * h) (h + h * mr U)) by ring; lra|]. split; [lra|]. split; [lra|].
      assert (K * (1 + (gb + h * mc U) + (1 + (h * mr U + 0 * mc U + 0 * mr U)) + 2 * (ge + (z1 + z3))) <=
              K * (1 + (gb + 1 * mc U) + (1 + (1 * mr U + 0 * mc U + 0 * mr U)) + 2 * (ge + (z2 + z4)))) by (apply Qmult_le_l'; lra).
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
Local Notation real_bounded := (reach.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation loss := (bt_loss (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation diam := (bt_diam (Bt := Bt)).
#[local] Existing Instance bt_setoid.
Context {d : nat} (rhs : @tuple (S d) (PolyExpr C)).
Variable K : Q.
Hypotheses (K8 : 8 <= K) (HK : Qabs loss <= K).
Local Notation const_rel := (const_rel (CR := CR) (Ev := Ev) (Bt := Bt) K).
#[local] Instance maj_ring4 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp4 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops4 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.

Definition fabs : @tuple (S d) (@mpoly Q (S d)) := tuple_map (mpoly_map c_norm) (vecp (fun c : C => c) (S d) rhs).

Definition norm_rel (c : C) (a : Q) := c_norm c <= a.

Lemma norm_rel_ops : norm_rel zero zero /\ norm_rel one one /\
  (forall a b a' b', norm_rel a b -> norm_rel a' b' -> norm_rel (add a a') (add b b')) /\
  (forall a b a' b', norm_rel a b -> norm_rel a' b' -> norm_rel (mul a a') (mul b b')).
Proof.
  unfold norm_rel. split; [|split; [|split]].
  - apply c_norm0.
  - apply c_norm1.
  - intros a b a' b' Ha Ha'. eapply Qle_trans; [apply c_norm_add|]. cbn [add Q_rawRing]. lra.
  - intros a b a' b' Ha Ha'. eapply Qle_trans; [apply c_norm_mul|]. cbn [mul Q_rawRing].
    apply Qmult_le_compat_nonneg; split; auto; apply c_norm_nonneg.
Qed.

Lemma rhs_norm_rel : trel (mrel norm_rel (S d)) (vecp (fun c : C => c) (S d) rhs) fabs.
Proof.
  intros i Hi a b. unfold fabs. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly C (S d))) by auto.
  rewrite (tuple_nth_indep _ i a zero) by (unfold vecp; rewrite ?tuple_map_length; auto).
  apply mrel_map_self. intros c. unfold norm_rel. apply Qle_refl.
Qed.

Definition fabs_list i N : list (@mpoly Q (S d)) :=
  scale_list (fun k a => inv_fact k * a) (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N).

Lemma inv_fact_pos k : Qeq (inv_fact k) (1 # fact_pos k).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [inv_fact fact_pos]. rewrite IH. reflexivity. Qed.

(* the coefficient of order 0 is the variable x_i *)
Lemma fabs_list_hd i N : (i < S d)%nat -> exists p0 ps, rev (fabs_list i N) = p0 :: ps /\ forall x, eval_at d p0 x == x.
Proof.
  intros Hi. unfold fabs_list. set (sc := fun k a => inv_fact k * a).
  assert (T : exists l, taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N = l ++ poly_comp1 i :: nil).
  { induction N as [|N [l IH]]; [exists nil; reflexivity|]. cbn [taylor_list]. rewrite IH. eexists (_ :: l). reflexivity. }
  destruct T as [l ->].
  assert (Sl : exists l', scale_list sc (l ++ poly_comp1 i :: nil) = l' ++ mpoly_map (sc 0%nat) (poly_comp1 i) :: nil).
  { induction l as [|q l [l' IH]]; [exists nil; reflexivity|]. cbn [app scale_list]. rewrite IH. eexists (_ :: l'). reflexivity. }
  destruct Sl as [l' ->]. exists (mpoly_map (sc 0%nat) (poly_comp1 i)), (rev l').
  split; [rewrite rev_app_distr; reflexivity|]. intros x. unfold eval_at.
  assert (X : Qeq (eval_tuple (mpoly_map (sc 0%nat) (poly_comp1 i)) (cvec (S d) x)) (sc 0%nat (eval_tuple (poly_comp1 i) (cvec (S d) x)))).
  { refine (eval_mpoly_map (A := Q) sc _ _ _ _ 0 _ _ _); unfold sc.
    - intros k a b E. change (Qeq (inv_fact k * a) (inv_fact k * b)). rewrite (E : Qeq a b). reflexivity.
    - intros k. change (Qeq (inv_fact k * 0) 0). ring.
    - intros k a b. change (Qeq (inv_fact k * (a + b)) (inv_fact k * a + inv_fact k * b)). ring.
    - intros k a b. change (Qeq (inv_fact k * (a * b)) (a * (inv_fact k * b))). ring. }
  rewrite X. pose proof (poly_comp1_eval (cvec (S d) x) i) as Y. rewrite cvec_nth in Y by exact Hi.
  change (Qeq (1 * eval_tuple (poly_comp1 i) (cvec (S d) x)) x). rewrite Qmult_1_l. exact Y.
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

Lemma Fis_bounded {Nmax} (F : @tuple (S d) (list (@mpoly C (S d)))) w (w0 : (0 <= w)%Z) N i :
  F = taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax -> (N <= Nmax)%nat -> (i < S d)%nat ->
  let l := tuple_nth i (ball_Fis w d F) nil in
  Forall2 (mrel (const_rel w) (S d)) (fabs_list i N) (skipn (length l - S N) l).
Proof.
  intros -> HN Hi l. unfold l, ball_Fis, taylor_lists.
  rewrite (tuple_map_nth _ _ _ _ (nil : list (@mpoly C (S d)))) by auto.
  destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ zero), T by auto.
  rewrite scale_list_length, taylor_list_length. replace (S Nmax - S N)%nat with (Nmax - N)%nat by lia. unfold fabs_list.
  rewrite <- (taylor_list_skipn (poly_lie_deriv fabs) (poly_comp1 i) Nmax N HN), <- scale_list_skipn.
  apply Forall2_skipn, (scale_list_rel (fun a c => norm_rel c a)).
  { intros k a c Hc. cbv zeta. apply (const_rel_proper w ((1 # fact_pos k) * a)); [rewrite inv_fact_pos; reflexivity|apply norm_rel_const; auto]. }
  apply Forall2_mrel_flip. destruct norm_rel_ops as [R0 [R1 [Ra Rm]]].
  apply (lie_taylor_list_rel norm_rel R0 R1 Ra Rm d _ _ Nmax i rhs_norm_rel).
Qed.

Definition kmax (M : Q) : nat := Z.to_nat (Z.log2_up (Qceiling (M + 1 + 2 * K * (2 + M)))).

Definition radius_max (M : Q) : Q :=
  let P := poly_M (Maj (qpow 2 (kmax M)) 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M 1 0)) in
  4 * (mc P + mr P + 2 * mu P).

(* the constants in the bound for the diameters after a step from balls with points of norm
   at most M *)
Definition growth_const (N : nat) (M : Q) : Q :=
  fold_right Qmax 0 (map (fun i => mr (taylor_unit K d (fabs_list i N) M)) (seq 0 (S d))).
Definition rounding_const (N : nat) (M : Q) : Q :=
  fold_right Qmax 0 (map (fun i => taylor_round K d (fabs_list i N) M (2 * qpow 2 (kmax M) + 2)) (seq 0 (S d))) + 4.

Lemma rounding_const_ge4 N M : 4 <= rounding_const N M.
Proof.
  unfold rounding_const.
  pose proof (fold_max_nonneg (fun i => taylor_round K d (fabs_list i N) M (2 * qpow 2 (kmax M) + 2)) (seq 0 (S d))). lra.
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
  unfold reach.bounded. rewrite real_bounded_by. unfold sup. cbn [bpow2 m e mc mr mu]. change (2 * 0)%Z with 0%Z. rewrite Z.add_0_r. rewrite !(size_ulp w).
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
Lemma step_bound {Nmax} (F : @tuple (S d) (list (@mpoly C (S d)))) N (y y' : @tuple (S d) Bt) M r s :
  F = taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax -> (1 <= N <= Nmax)%nat -> 0 <= r <= 1 ->
  (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M r) ->
  step w (ball_rhs w d rhs) (ball_Fis w d F) N s y = Some y' ->
  forall i, (i < S d)%nat -> diam w (tuple_nth i y' (bt_zero w)) <=
    (1 + growth_const N M * len s) * r + 2 * trunc y N s + rounding_const N M * ulp w.
Proof.
  intros HF HN [r0 r1] By Es. rename r into rho.
  assert (M0 : 0 <= M) by exact (proj1 (By 0%nat ltac:(lia))).
  pose proof (radius_bounded y M rho (conj r0 r1) By) as [R0 _].
  unfold trunc_error. set (h := 1 # Z.to_pos (Z.shiftl 1 s)) in *.
  change (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) with h.
  set (q := radius w (weight_exp w y) (ball_rhs w d rhs) y * h) in *.
  set (k := weight_exp w y) in *.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  assert (q0 : 0 <= q) by (unfold q; apply Qmult_le_0_compat; auto).
  unfold step, step_at in Es. cbv zeta in Es. fold k h q in Es.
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
  pose proof (Fis_bounded F w w0 N i HF ltac:(lia) Hi) as HL.
  destruct (fabs_list_hd i N Hi) as [p0 [ps [RL Hp0]]].
  assert (Hg : eval_growth d p0 M == 1) by (unfold eval_growth; rewrite !Hp0; change (Qeq (M + 1 - M) 1); ring).
  pose proof (taylor_diam K K8 HK w w0 d _ _ HL y M rho s r0 r1 C0 Cw By p0 ps (t' + 1)%Z (2 * qpow 2 (kmax M) + 2)
                RL Hg ltac:(lia) ltac:(lra)) as TR.
  unfold taylor_ball in TR. fold h in TR.
  pose proof (fold_max_ge (fun i => mr (taylor_unit K d (fabs_list i N) M)) _ i (in_seq0 i (S d) Hi)) as GA.
  pose proof (fold_max_ge (fun i => taylor_round K d (fabs_list i N) M (2 * qpow 2 (kmax M) + 2)) _ i (in_seq0 i (S d) Hi)) as GB.
  cbv beta in GA, GB. fold (growth_const N M) in GA.
  pose proof (Qmult_le_compat_r _ _ (ulp w) GB ltac:(discriminate)) as GB'. cbv beta in GB'.
  pose proof (Qmult_le_compat_r _ _ _ (Qmult_le_compat_r _ _ _ GA h0) r0) as GA'.
  apply (Qle_trans _ _ _ TR). unfold rounding_const. rewrite Qmult_plus_distr_l. lra.
Qed.
End RadiusBound.
End Coefficients.

(** * Bounds for the centers through the solution *)
Lemma time_nonneg ss : 0 <= time ss.
Proof.
  unfold time. rewrite Qred_correct.
  assert (G : forall l q, 0 <= q -> 0 <= fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s))) l q).
  { induction l as [|x l IH]; intros q Q0; simpl; auto. apply IH.
    assert (0 <= 1 # Z.to_pos (Z.shiftl 1 x)) by (unfold QArith_base.Qle; simpl; lia). lra. }
  apply G. lra.
Qed.

Section ApproxRounded.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{BA : !BallApprox E Bt}.

Class ApproxRounded := approx_diam w x q : (0 <= w)%Z -> (`|x| <= inject_Q q)%alg ->
  bt_diam w (bt_of w x) <= bt_loss (E := E) (Bt := Bt) * (1 + q) * ulp w.
End ApproxRounded.

#[global] Instance real_approx_rounded : ApproxRounded (CR := BRealConstructive) (E := BR) (Bt := ball).
Proof.
  intros w x q w0 Hq. pose proof (bound_nonneg _ _ Hq). cbn [bt_diam real_ball_ops bt_loss real_rounding]. rewrite size_ulp.
  pose proof (bs_e x (Z.to_N w)). apply Qmult_le_compat_r; [|discriminate]. apply (Qle_trans _ (inject_Z 8)); [|change (inject_Z 8) with 8; lra].
  rewrite <- Zle_Qle. cbv [bt_of real_approx]. lia.
Qed.

Section EndPoints.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{BA : !BallApprox E Bt}
  `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

Lemma end_bounded (Y : CRcarrier CR -> @tuple (S d) E) (T B : Q) w N pre yb : (0 <= w)%Z -> (N <= Nmax)%nat ->
  ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  (forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat -> CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B)) ->
  time pre <= T -> brun D w N pre = Some yb ->
  forall i, (i < S d)%nat -> let b := tuple_nth i yb (bt_zero w) in
  bounded_by (CR := CR) (E := E) w b (B + bt_diam w b) (bt_diam w b).
Proof.
  intros w0 LN [Y0 DY] HB HT E' i Hi b. rewrite (brun_run _ _ _ _ LN) in E'.
  assert (Yb : inbE w (tuple_nth i (Y (inject_Q (time pre))) zero) (tuple_nth i yb (bt_zero w))).
  { destruct pre as [|s pre'].
    - cbn [run] in E'. injection E' as <-. change (time nil) with 0%Q.
      refine (inbE_proper w _ _ _ _ (y0_inb D w w0 i Hi zero (bt_zero w))).
      apply tuple_nth_proper; [symmetry; exact Y0|reflexivity].
    - assert (Hr : run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) (const_order N (s :: pre')) (ball_y0 D w) <> None)
        by (rewrite E'; discriminate).
      destruct (ball_run_correct (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) Nmax w _ _ (const_order N (s :: pre')) (start D) (ball_y0 D w)
                  w0 (encl_D D w w0) (const_order_ok _ _ (s :: pre') LN) ltac:(simpl; lia) (y0_inb D w w0) Hr) as [Y' [[_ Sb] U]].
      specialize (Sb _ yb (le_n _)). rewrite firstn_all in Sb. specialize (Sb E' i Hi zero (bt_zero w)).
      rewrite const_order_snd in *. rename Sb into X.
      rewrite firstn_all2 in X by (unfold const_order; rewrite length_map; apply le_n).
      assert (L : CRle CR (inject_Q (time (s :: pre'))) (inject_Q T)) by (apply Qle; exact HT).
      assert (I : in_interval (inject_Q 0) (inject_Q (time (s :: pre'))) (inject_Q (time (s :: pre')) : CRcarrier CR))
        by (split; [apply Qle, time_nonneg|apply le_refl]).
      pose proof (U Y (pair Y0 (solution_restrict _ _ _ _ _ _ (le_refl _) L DY)) _ I) as UY.
      refine (inbE_proper w _ _ _ _ X). apply tuple_nth_proper; [symmetry; exact UY|reflexivity]. }
  assert (I : in_interval (inject_Q 0) (inject_Q T) (inject_Q (time pre) : CRcarrier CR)) by (split; apply Qle; [apply time_nonneg|exact HT]).
  specialize (HB _ I i ltac:(lia)).
  fold b in Yb. pose proof (bound_nonneg _ _ HB). pose proof (bound_nonneg _ _ (inbE_diam w _ _ b w0 Yb Yb)).
  split; [lra|]. split; [|split; [auto|apply Qle_refl]]. intros x Hx.
  rewrite Qplus, addC. rewrite (vadd_vsub x (tuple_nth i (Y (inject_Q (time pre))) zero)).
  apply (le_trans _ _ _ (norm_triangle _ _)). exact (le_le_plus_le _ _ _ _ (inbE_diam w _ _ b w0 Hx Yb) HB).
Qed.
End EndPoints.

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

Lemma time_snoc pre s : Qeq (time (pre ++ cons s nil)) (time pre + (1 # Z.to_pos (Z.shiftl 1 s))).
Proof. unfold time. rewrite !Qred_correct, fold_left_app. reflexivity. Qed.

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

(** * A discrete version of Gronwall's inequality *)
(* If d' <= (1 + a h) d + eta h in every step of size h and d <= eta at the start, then d is
   at most 2 eta (1 + t)^n after time t <= T, where n >= (a + 1) (T + 1). *)
Section Gronwall.
Variables (a eta T : Q) (n : nat).
Hypotheses (a0 : 0 <= a) (eta0 : 0 <= eta) (Hn : (a + 1) * (T + 1) <= inject_Z (Z.of_nat n)).

Definition diam_bound t := 2 * eta * qpow (1 + t) n - eta.

Lemma qpow_ge1 t : 0 <= t -> 1 <= qpow (1 + t) n.
Proof. intros t0. rewrite <- (qpow_one n) at 1. apply qpow_mono; lra. Qed.

Lemma diam_bound_ge t : 0 <= t -> eta <= diam_bound t.
Proof. intros t0. unfold diam_bound. pose proof (Qmult_le_l' _ _ _ eta0 (qpow_ge1 t t0)). lra. Qed.

Lemma growth t h : 0 <= t <= T -> 0 <= h -> (1 + (a + 1) * h) * qpow (1 + t) n <= qpow (1 + t + h) n.
Proof.
  intros [t0 tT] h0. set (x := h / (1 + t)).
  assert (Ex : Qeq (x * (1 + t)) h) by (unfold x; field; lra).
  assert (x0 : 0 <= x) by (apply Qle_shift_div_l; lra).
  assert (E : Qeq (1 + t + h) ((1 + t) * (1 + x))) by (rewrite <- Ex at 1; ring).
  rewrite (qpow_eq _ _ n E), qpow_mul, Qmult_comm. apply Qmult_le_l'; [apply qpow_nonneg; lra|].
  apply (Qle_trans _ (1 + inject_Z (Z.of_nat n) * x)); [|apply bernoulli, x0].
  assert ((a + 1) * (1 + t) <= inject_Z (Z.of_nat n)) by (apply (Qle_trans _ ((a + 1) * (T + 1))); [apply Qmult_le_l'; lra|exact Hn]).
  assert ((a + 1) * (1 + t) * x <= inject_Z (Z.of_nat n) * x) by (apply Qmult_le_compat_r; assumption).
  assert (Qeq ((a + 1) * h) ((a + 1) * (1 + t) * x)) by (rewrite <- Ex at 1; ring). lra.
Qed.

Lemma gronwall_step t h t' d d' : 0 <= t <= T -> 0 <= h -> Qeq t' (t + h) ->
  d <= diam_bound t -> d' <= (1 + a * h) * d + eta * h -> d' <= diam_bound t'.
Proof.
  intros t0 h0 Et Hd Hd'. pose proof (growth t h t0 h0) as Gr. pose proof (qpow_ge1 t (proj1 t0)) as Q1'.
  assert (E : Qeq (1 + t + h) (1 + t')) by (rewrite Et; ring). rewrite (qpow_eq _ _ n E) in Gr.
  assert (x0 : 0 <= a * h) by (apply Qmult_le_0_compat; assumption).
  assert (X := Qmult_le_l' _ _ (1 + a * h) ltac:(lra) Hd). unfold diam_bound in *.
  set (q := qpow (1 + t) n) in *. set (q' := qpow (1 + t') n) in *.
  pose proof (Qmult_le_l' _ _ _ eta0 Gr) as X1.
  pose proof (Qmult_le_0_compat _ _ eta0 h0) as eh. pose proof (Qmult_le_l' _ _ _ eh Q1') as X2.
  pose proof (Qmult_le_0_compat _ _ eta0 x0) as X3. lra.
Qed.
End Gronwall.

#[local] Opaque growth_const rounding_const.

Section Reach.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := Ev) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)}.
#[local] Existing Instance bt_setoid.
Local Notation bounded := (bounded (CR := CR) (E := Ev) (Bt := Bt)).
Local Notation real_bounded := (reach.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
Local Notation diam := (bt_diam (Bt := Bt)).
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).
Hypothesis HN : (1 <= Nmax)%nat.
Variables (Y : CRcarrier CR -> @tuple (S d) Ev) (T B : Q).
Hypothesis HY : ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y.
Hypothesis HB : forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
  CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).

Let L := 8 + Qabs (bt_loss (CR := CR) (E := Ev) (Bt := Bt)).
Let M := Qabs B + 1.
Let I0 := L * (1 + Qabs B).
Let Rm := radius_max (ivp_rhs ivp) L M.
Let a := fold_right Qmax 0 (map (fun N => growth_const (ivp_rhs ivp) L N M) (seq 0 (S Nmax))).
Let round N := rounding_const (ivp_rhs ivp) L N M.
Let c := fold_right Qmax 0 (map round (seq 0 (S Nmax))).
Let G := qpow 2 (kmax L M).
Let K := 4 * (G * Rm) + c.
Let n := Z.to_nat (Qceiling ((a + 1) * (Qabs T + 1))).
Let C0 := K + I0.
Let Lx := Z.log2_up (Qceiling (4 * Rm)).

Lemma L8 : 8 <= L.
Proof. unfold L. pose proof (Qabs_nonneg (bt_loss (CR := CR) (E := Ev) (Bt := Bt))). lra. Qed.

Lemma HL : Qabs (bt_loss (CR := CR) (E := Ev) (Bt := Bt)) <= L.
Proof. unfold L. lra. Qed.

Lemma I0_nonneg : 0 <= I0.
Proof. apply Qmult_le_0_compat; [pose proof L8|pose proof (Qabs_nonneg B)]; lra. Qed.

Lemma Rm_nonneg : 0 <= Rm.
Proof.
  assert (M1 : 1 <= M) by (unfold M; pose proof (Qabs_nonneg B); lra).
  set (w := Z.log2_up (Qceiling L)). assert (w0 : (0 <= w)%Z) by apply Z.log2_up_nonneg.
  assert (Lw : L * ulp w <= 1).
  { rewrite <- (ulp_p w w0), (Qmult_comm (ulp w)). apply Qmult_le_compat_r; [|discriminate].
    apply (Qle_trans _ _ _ (Qle_ceiling L)). rewrite <- Zle_Qle, Z.shiftl_1_l.
    destruct (Z.le_gt_cases (Qceiling L) 1); [pose proof (Z.pow_pos_nonneg 2 w); lia|apply Z.log2_up_spec; lia]. }
  assert (Hz : forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i (cvec (S d) (bt_zero w)) (bt_zero w)) M 1).
  { intros i Hi. rewrite cvec_nth by auto. 
    apply (bounded_by_weaken _ _ _ _ _ _ (proj2 (bE_zero L HL w w0 1 ltac:(lra)))); cbn [mc mr mu cst maj_round]; lra. }
  destruct (radius_bounded (ivp_rhs ivp) L L8 HL w w0 (cvec (S d) (bt_zero w)) M 1 ltac:(lra) Hz). unfold Rm. lra.
Qed.

Lemma G_nonneg : 0 <= G.
Proof. unfold G. rewrite qpow2. change 0 with (inject_Z 0). rewrite <- Zle_Qle. apply Z.pow_nonneg. lia. Qed.

Lemma Lx_nonneg : (0 <= Lx)%Z.
Proof. apply Z.log2_up_nonneg. Qed.

Lemma a_nonneg : 0 <= a.
Proof. apply (fold_max_nonneg (fun N => growth_const (ivp_rhs ivp) L N M)). Qed.

Lemma n_a : (a + 1) * (Qabs T + 1) <= inject_Z (Z.of_nat n).
Proof. unfold n. apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. Qed.

Lemma round_le N : (N <= Nmax)%nat -> round N <= c.
Proof. intros HN'. apply (fold_max_ge round), in_seq0. lia. Qed.

Lemma c_ge2 : 2 <= c.
Proof. pose proof (round_le 0 (Nat.le_0_l _)). pose proof (rounding_const_ge4 (ivp_rhs ivp) L 0 M). unfold round in *. lra. Qed.

Lemma K_nonneg : 0 <= K.
Proof. unfold K. pose proof c_ge2. pose proof (Qmult_le_0_compat _ _ G_nonneg Rm_nonneg). lra. Qed.

(** * Induction on the steps *)
(* g is the number of bits of the error bound: the truncation error of a step is at most
   8 M h 2^-g (guard), and h 2^-g >= 2^-w (room). *)
Section Large.
Variables (w g : Z) (N : nat) (j : Z).
Hypothesis g0 : (0 <= g)%Z.
Hypothesis j0 : (0 <= j)%Z.
Hypothesis N1 : (1 <= N)%nat.
Hypothesis NN : (N <= Nmax)%nat.
Hypothesis guard : (g <= (j + 2) * Z.of_nat N)%Z.
Hypothesis room : (Lx + j + g <= w)%Z.
Hypothesis Gb : 2 * (C0 * qpow (2 + Qabs T) n) <= 1 * e2 g.

Lemma gw : (g <= w)%Z. Proof. pose proof Lx_nonneg. lia. Qed.

Lemma w_nonneg : (0 <= w)%Z. Proof. pose proof gw. lia. Qed.

(* the errors of a step of size h are at most eta h, and the diameters after time t at most
   diam_bound t *)
Let eta := C0 * ulp g.
Local Notation diam_bound := (diam_bound eta n).
Definition error_invariant ss (y : @tuple (S d) Bt) :=
  forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= diam_bound (time ss).

Lemma C0_nonneg : 0 <= K /\ 0 <= I0 /\ 0 <= C0.
Proof. pose proof K_nonneg. pose proof I0_nonneg. unfold C0. lra. Qed.

Lemma eta_nonneg : 0 <= eta.
Proof. apply Qmult_le_0_compat; [apply C0_nonneg|discriminate]. Qed.

Lemma diam_bound_small t eps : 0 <= t -> t <= Qabs T + 1 -> 2 * (C0 * qpow (2 + Qabs T) n) <= eps * e2 g -> diam_bound t <= eps.
Proof.
  intros t0 tT He. pose proof eta_nonneg. pose proof (ulp_p g g0) as Up.
  assert (eta * qpow (1 + t) n <= eta * qpow (2 + Qabs T) n) by (apply Qmult_le_l'; [assumption|apply qpow_mono; lra]).
  pose proof (Qmult_le_compat_r _ _ (ulp g) He ltac:(discriminate)) as X.
  assert (Qeq (eps * e2 g * ulp g) eps) by (transitivity (eps * (ulp g * e2 g)); [ring|rewrite Up; ring]).
  assert (Qeq (2 * (C0 * qpow (2 + Qabs T) n) * ulp g) (2 * (eta * qpow (2 + Qabs T) n))) by (unfold eta; ring).
  unfold diam_bound. lra.
Qed.

Lemma error_invariant_bounded ss y : srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T -> error_invariant ss y ->
  0 <= diam_bound (time ss) <= 1 /\
  forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M (diam_bound (time ss)).
Proof.
  intros E Tl Hb. pose proof (time_nonneg ss) as t0. pose proof (Qle_Qabs T).
  pose proof eta_nonneg. pose proof (diam_bound_ge eta n eta_nonneg _ t0).
  assert (r1 : diam_bound (time ss) <= 1) by (apply diam_bound_small; [exact t0|lra|exact Gb]).
  split; [split; [lra|exact r1]|]. intros i Hi.
  assert (E' : brun D w N ss = Some y) by (rewrite (brun_run _ _ _ _ NN); exact (srun_run D w N j ss _ _ E)).
  pose proof (end_bounded D Y T B w N ss y w_nonneg NN HY HB Tl E' i Hi) as Hy. cbv zeta in Hy.
  specialize (Hb i Hi). set (b := tuple_nth i y (bt_zero w)) in *.
  pose proof (Qle_Qabs B). 
  apply (bounded_by_weaken _ _ _ _ _ _ Hy); unfold M; lra.
Qed.

(** ** A single step *)
(* the points of the balls y have norm at most M, and their diameters are at most r *)
Local Notation balls_bounded y r := (forall i, (i < S d)%nat -> bounded_by (CR := CR) (E := Ev) w (tuple_nth i y (bt_zero w)) M r).
Local Notation rate y := (radius w (weight_exp w y) (ball_rhs w d (ivp_rhs ivp)) y).
Local Notation trunc y s := (trunc_error N (weight_exp w y) (rate y) s).
Local Notation len s := (1 # Z.to_pos (Z.shiftl 1 s)).

(* the step sizes are at least 2^-(Lx + j) *)
Lemma step_size_le y r : 0 <= r <= 1 -> balls_bounded y r -> (step_size j (rate y) <= Lx + j)%Z.
Proof.
  intros r01 Hy. destruct (radius_bounded (ivp_rhs ivp) L L8 HL w w_nonneg y M r r01 Hy) as [_ RR].
  fold Rm in RR. unfold step_size.
  assert (Z.log2_up (Qceiling (4 * rate y)) <= Lx)%Z by (apply Z.log2_up_le_mono, Qceiling_resp_le; lra). lia.
Qed.

(* the truncation and rounding errors of a step *)
Lemma step_errors y s r : 0 <= r <= 1 -> balls_bounded y r -> s = step_size j (rate y) ->
  0 <= trunc y s /\ 2 * trunc y s + c * ulp w <= eta * len s.
Proof.
  intros Hr Hy Es. pose proof (step_size_le y r Hr Hy) as Sw. rewrite <- Es in Sw.
  destruct (radius_bounded (ivp_rhs ivp) L L8 HL w w_nonneg y M r Hr Hy) as [R0 RR]. fold Rm in RR.
  pose proof (weight_le L L8 HL w w_nonneg y M r Hr Hy) as Kk.
  destruct (step_size_spec N (weight_exp w y) _ g _ s g0 j0 guard (radius_ge1 w _ _ y w_nonneg) Es) as [s0 [_ Ctr]].
  pose proof (h_e2 s s0) as hs. pose proof c_ge2 as c2. pose proof I0_nonneg as i0.
  set (tr := trunc y s) in *. set (h := len s) in *. assert (h0 : 0 < h) by reflexivity.
  assert (tr0 : 0 <= tr) by (apply Qmult_le_0_compat; [apply qpow_nonneg; discriminate|]; apply Qmult_le_0_compat; [discriminate|];
    apply qpow_nonneg, Qmult_le_0_compat; [exact R0|discriminate]).
  split; [exact tr0|].
  assert (Gk : 0 <= qpow 2 (weight_exp w y) <= G).
  { unfold G. rewrite !qpow2. change 0 with (inject_Z 0). rewrite <- !Zle_Qle.
    split; [apply Z.pow_nonneg; lia|apply Z.pow_le_mono_r; lia]. }
  assert (T1 : tr * e2 (s + g) <= 2 * (G * Rm)).
  { apply (Qle_trans _ _ _ Ctr). apply Qmult_le_l'; [discriminate|]. apply Qmult_le_compat_nonneg; split; lra. }
  assert (T2 : c * ulp w * e2 (s + g) <= c).
  { assert (e2 (s + g) <= e2 w) by (apply e2_mono; pose proof g0; lia).
    assert (X : c * ulp w * e2 (s + g) <= c * ulp w * e2 w) by (apply Qmult_le_l'; [apply Qmult_le_0_compat; [lra|discriminate]|assumption]).
    rewrite <- (Qmult_assoc c (ulp w) (e2 w)), (ulp_p w w_nonneg) in X. lra. }
  apply (Qmult_le_r _ _ (e2 (s + g))); [apply e2_pos; pose proof g0; lia|].
  assert (E : Qeq (eta * h * e2 (s + g)) C0).
  { rewrite shiftl_add by (exact s0 || exact g0). pose proof (ulp_p g g0) as Up.
    transitivity (C0 * (ulp g * e2 g) * (h * e2 s)); [unfold eta; ring|rewrite Up, hs; ring]. }
  rewrite E. unfold C0, K. lra.
Qed.

(* the diameters after a step *)
Lemma step_diam y y' s r : 0 <= r <= 1 -> balls_bounded y r ->
  next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y') ->
  forall i, (i < S d)%nat -> diam w (tuple_nth i y' (bt_zero w)) <= (1 + a * len s) * r + (2 * trunc y s + c * ulp w).
Proof.
  intros Hr Hy St i Hi. apply next_step_run in St as [Es St].
  pose proof (step_bound (ivp_rhs ivp) L L8 HL w w_nonneg (Fis_at D Nmax) N y y' M r s (Fis_at_ok D Nmax) (conj N1 NN)
                Hr Hy St i Hi) as Bd.
  pose proof (Qmult_le_compat_r _ _ (ulp w) (round_le N NN) ltac:(discriminate)).
  assert (Aa : growth_const (ivp_rhs ivp) L N M <= a) by (apply (fold_max_ge (fun N => growth_const (ivp_rhs ivp) L N M)), in_seq0; lia).
  pose proof (Qmult_le_l' _ _ _ (proj1 Hr) (Qmult_le_compat_r _ _ (len s) Aa ltac:(discriminate))).
  unfold round in *. set (h := len s) in *. lra.
Qed.

Lemma narrow_ok y : (forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= 1) -> narrow (d := d) w y = true.
Proof. intros Hy. apply forallb_forall. intros i Hi. apply in_seq in Hi. apply Qle_bool_iff, Hy. lia. Qed.

(** ** Induction *)
Lemma error_invariant_step ss s y y' : srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  error_invariant ss y -> srun D w N j (cons s nil) y = Some y' -> error_invariant (ss ++ cons s nil) y'.
Proof.
  intros E Tl Hb Gs i Hi. destruct (error_invariant_bounded ss y E Tl Hb) as [r01 Hy].
  cbn [srun] in Gs. destruct next_step as [[s' y1]|] eqn:St; [|discriminate].
  destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. injection Gs as ->.
  destruct (step_errors y s _ r01 Hy (proj1 (next_step_run _ _ _ _ _ _ _ _ St))) as [_ De].
  pose proof (step_diam y y' s _ r01 Hy St i Hi). pose proof (Qle_Qabs T).
  apply (gronwall_step a eta (Qabs T) n a_nonneg eta_nonneg n_a (time ss) (len s) _ (diam_bound (time ss)));
    [split; [apply time_nonneg|lra]|discriminate|apply time_snoc|apply Qle_refl|lra].
Qed.

Lemma error_invariant_run ss : forall y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T -> error_invariant ss y.
Proof.
  induction ss as [|s ss IH] using rev_ind; intros y E Tl.
  - injection E as <-. pose proof (e2_pos w w_nonneg) as Ew. pose proof I0_nonneg as i0.
    intros i Hi. unfold ball_y0. rewrite (tuple_map_nth _ _ _ _ (tuple_nth i (start D) zero)) by auto.
    apply (Qle_trans _ (I0 * ulp w)).
    { change (time nil) with 0 in Tl.
      assert (In : in_interval (inject_Q 0) (inject_Q T) (inject_Q 0 : CRcarrier CR)) by (split; [apply le_refl|apply Qle; exact Tl]).
      pose proof (HB _ In i ltac:(lia)) as Bi.
      assert (Sb : CRle CR (norm (tuple_nth i (start D) zero)) (inject_Q (Qabs B))).
      { apply (le_trans _ (norm (tuple_nth i (Y (inject_Q 0)) zero))).
        - assert (E0 : SetoidClass.equiv (tuple_nth i (start D) zero) (tuple_nth i (Y (inject_Q 0)) zero)) by (apply tuple_nth_proper; [symmetry; exact (fst HY)|reflexivity]).
          rewrite E0. apply le_refl.
        - apply (le_trans _ _ _ Bi). apply Qle, Qle_Qabs. }
      rewrite (tuple_nth_indep (start D) i _ zero) by auto.
      apply (Qle_trans _ _ _ (approx_diam w _ _ w_nonneg Sb)). pose proof (Qabs_nonneg B).
      apply Qmult_le_compat_r; [|discriminate]. unfold I0. apply Qmult_le_compat_r; [|lra].
      pose proof (Qle_Qabs (bt_loss (CR := CR) (E := Ev) (Bt := Bt))). unfold L. lra. }
    apply (Qle_trans _ eta); [|apply (diam_bound_ge eta n eta_nonneg); discriminate].
    assert (Ug : ulp w <= ulp g).
    { apply inv_le; [exact g0|]. rewrite <- (ulp_p w w_nonneg). apply Qmult_le_l'; [discriminate|].
      apply e2_mono; pose proof g0; pose proof gw; lia. }
    pose proof K_nonneg. unfold eta, C0. apply Qmult_le_compat_nonneg; split; try lra. discriminate.
  - rewrite srun_snoc in E. destruct (srun D w N j ss (ball_y0 D w)) as [y1|] eqn:E1; [|discriminate].
    assert (Tl0 : time ss <= T).
    { rewrite time_snoc in Tl. assert (0 < 1 # Z.to_pos (Z.shiftl 1 s)) by reflexivity. lra. }
    exact (error_invariant_step ss s y1 y E1 Tl0 (IH y1 eq_refl Tl0) E).
Qed.

(* the last step may go beyond T *)
Lemma diam_small ss y eps : srun D w N j ss (ball_y0 D w) = Some y -> 0 <= T -> time (removelast ss) <= T ->
  2 * (C0 * qpow (2 + Qabs T) n) <= eps * e2 g ->
  forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= eps.
Proof.
  intros E T0 Tl He i Hi. pose proof (Qle_Qabs T) as TT.
  assert (X : error_invariant ss y /\ time ss <= Qabs T + 1).
  { destruct ss as [|s ss _] using rev_ind.
    - split; [apply error_invariant_run; [exact E|exact T0]|]. change (time nil) with 0. lra.
    - rewrite removelast_last in Tl. rewrite srun_snoc in E.
      destruct (srun D w N j ss (ball_y0 D w)) as [y1|] eqn:E1; [|discriminate].
      split; [exact (error_invariant_step ss s y1 y E1 Tl (error_invariant_run ss y1 E1 Tl) E)|].
      cbn [srun] in E. destruct next_step as [[s' y']|] eqn:St; [|discriminate].
      destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. apply next_step_run, proj2, step_exp_range in St.
      rewrite time_snoc. assert (1 # Z.to_pos (Z.shiftl 1 s) <= 1) by (unfold QArith_base.Qle; cbn [Qnum Qden]; lia). lra. }
  destruct X as [X Ts]. exact (Qle_trans _ _ _ (X i Hi) (diam_bound_small _ eps (time_nonneg ss) Ts He)).
Qed.

Lemma step_choice ss y : srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y').
Proof.
  intros E Tl. set (r := radius w (weight_exp w y) (ball_rhs w d (ivp_rhs ivp)) y).
  pose proof (error_invariant_run ss y E Tl) as Hd.
  destruct (error_invariant_bounded ss y E Tl Hd) as [[rho0 r1] Hy]. unfold error_invariant in Hd.
  set (rho := diam_bound (time ss)) in *.
  rewrite next_step_ok, (narrow_ok y (fun i Hi => Qle_trans _ _ _ (Hd i Hi) r1)). cbv zeta. fold r.
  pose proof (step_size_le y rho (conj rho0 r1) Hy) as Sw. fold r in Sw. pose proof g0 as gn. pose proof w_nonneg as wn. set (s := step_size j r) in *.
  destruct (step_exp r) as [L0 L1].
  assert (Ls : (Z.log2_up (Qceiling (4 * r)) <= s)%Z) by (pose proof j0; unfold s, step_size; lia).
  set (Lr := Z.log2_up (Qceiling (4 * r))) in *. assert (s0 : (0 <= s)%Z) by lia.
  assert (q4 : r * (1 # Z.to_pos (Z.shiftl 1 s)) <= 1 # 4).
  { assert (e2 Lr <= e2 s) by (apply e2_mono; lia).
    apply (Qmult_le_r _ _ (e2 s) (e2_pos s s0)). rewrite <- Qmult_assoc, h_e2 by exact s0. lra. }
  unfold step, step_at. cbv zeta. fold r.
  assert (C' : (Qle_bool (r * (1 # Z.to_pos (Z.shiftl 1 s))) (1 # 4) && Z.leb 0 s && Z.leb s w)%bool = true).
  { rewrite !andb_true_iff, !Z.leb_le, Qle_bool_iff. repeat split; [exact q4|lia|lia]. }
  rewrite C'. eexists _, _. reflexivity.
Qed.
End Large.

Lemma params_large eps : 0 < eps -> exists c0, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c0 <= (j + 2) * Z.of_nat N)%Z -> (c0 + j <= w)%Z ->
  (0 <= w)%Z /\
  (forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
    exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y')) /\
  (forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> 0 <= T -> time (removelast ss) <= T ->
    forall i, (i < S d)%nat -> diam w (tuple_nth i y (bt_zero w)) <= eps).
Proof.
  intros e0. destruct (e2_large (2 * (C0 * qpow (2 + Qabs T) n) / eps)) as [j4 [j40 J4]].
  destruct (e2_large (2 * (C0 * qpow (2 + Qabs T) n))) as [j2 [j20 J2]].
  pose proof Lx_nonneg as l0. set (g := Z.max j2 j4). assert (g0 : (0 <= g)%Z) by lia.
  exists (Lx + g)%Z. intros w N j [N1 NN] j0 Hg Hw.
  assert (Gb : 2 * (C0 * qpow (2 + Qabs T) n) <= 1 * e2 g) by (assert (e2 j2 <= e2 g) by (apply e2_mono; lia); lra).
  split; [lia|]. split; [apply (step_choice w g N j); auto; lia|].
  intros ss y E T0 Tl. apply (diam_small w g N j ltac:(lia) j0 N1 NN ltac:(lia) ltac:(lia) Gb ss y eps E T0 Tl).
  assert (X : 2 * (C0 * qpow (2 + Qabs T) n) / eps <= e2 g) by (apply (Qle_trans _ _ _ J4), e2_mono; lia).
  apply (Qmult_le_compat_r _ _ eps) in X; [|lra]. rewrite (Qmult_comm eps).
  assert (Qeq (2 * (C0 * qpow (2 + Qabs T) n) / eps * eps) (2 * (C0 * qpow (2 + Qabs T) n))) by (field; lra). lra.
Qed.

Lemma run_extends_bounded : exists c0, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c0 <= (j + 2) * Z.of_nat N)%Z -> (c0 + j <= w)%Z ->
  forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', srun D w N j (ss ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  destruct (params_large 1 eq_refl) as [c0 Hc]. exists c0. intros w N j HN' j0 Hg Hw ss y E Tl.
  destruct (proj1 (proj2 (Hc w N j HN' j0 Hg Hw)) ss y E Tl) as [s [y' St]].
  exists s, y'. rewrite srun_snoc, E. cbn [srun]. rewrite St, Z.eqb_refl. reflexivity.
Qed.

Lemma time_step w s tn l : (0 <= s <= w)%Z -> Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time l) ->
  Qeq (tn + Z.shiftl 1 (w - s) # Z.to_pos (Z.shiftl 1 w)) (time (l ++ (s :: nil))).
Proof.
  intros Hs Tn. rewrite time_snoc, <- Tn.
  assert (Ew : Z.shiftl 1 w = (Z.shiftl 1 (w - s) * Z.shiftl 1 s)%Z) by (rewrite !Z.shiftl_1_l, <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Ew. assert (0 < Z.shiftl 1 (w - s))%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  assert (0 < Z.shiftl 1 s)%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  set (A := Z.shiftl 1 (w - s)) in *. set (S' := Z.shiftl 1 s) in *.
  unfold Qeq. cbn [Qnum Qden QArith_base.Qplus]. rewrite !Pos2Z.inj_mul, !Z2Pos.id by lia. nia.
Qed.

(** * The solver reaches T *)
Lemma steps_time w N j : forall k l tn y,
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  let '(b, l') := approx_run (ivp := ivp) D T w N j k l tn y in b = true -> T <= time (map fst l').
Proof.
  induction k as [|k IH]; intros l tn y Tn; rewrite approx_run_eq; unfold rev'; rewrite <- !rev_alt;
    (destruct Qle_bool eqn:Q; [intros _; rewrite <- Tn; apply Qle_bool_iff, Q|]); [discriminate|].
  destruct next_step as [[s y']|] eqn:St; [|discriminate]. apply next_step_run, proj2, step_exp_range in St.
  apply IH. cbn [rev]. rewrite map_app. apply time_step; [exact St|exact Tn].
Qed.

Lemma steps_reach w N j : (0 <= w)%Z -> (N <= Nmax)%nat ->
  (forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
     exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y')) ->
  forall k l tn y,
  srun D w N j (map fst (rev l)) (ball_y0 D w) = Some y ->
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  T <= time (map fst (rev l)) + inject_Z (Z.of_nat k) * (1 # Z.to_pos (Z.shiftl 1 w)) ->
  fst (approx_run (ivp := ivp) D T w N j k l tn y) = true.
Proof.
  intros w0 LN SC. induction k as [|k IH]; intros l tn y E Tn Hk; rewrite approx_run_eq;
    destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q; try reflexivity;
    apply not_true_iff_false in Q; rewrite Qle_bool_iff, Tn in Q; apply Qnot_le_lt in Q.
  { change (inject_Z (Z.of_nat 0)) with 0 in Hk. lra. }
  destruct (SC _ y E (Qlt_le_weak _ _ Q)) as [s [y' St]]. rewrite (next_step_lists D), St by exact LN.
  pose proof (step_exp_range _ _ _ _ _ _ _ (proj2 (next_step_run _ _ _ _ _ _ _ _ St))) as Ss.
  apply IH; cbn [rev]; rewrite map_app; cbn [map fst].
  - rewrite srun_snoc, E. cbn [srun]. rewrite St, Z.eqb_refl. reflexivity.
  - apply time_step; [exact Ss|exact Tn].
  - rewrite time_snoc. rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus in Hk. change (inject_Z 1) with 1 in Hk.
    assert (1 # Z.to_pos (Z.shiftl 1 w) <= 1 # Z.to_pos (Z.shiftl 1 s)).
    { apply inv_le; [lia|]. rewrite <- (h_e2 w) by lia. apply Qmult_le_l'; [discriminate|apply e2_mono; lia]. }
    lra.
Qed.

Lemma steps_before w N j : forall k l tn y,
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  (forall m, (m < length l)%nat -> time (map fst (firstn m (rev l))) <= T) ->
  let l' := snd (approx_run (ivp := ivp) D T w N j k l tn y) in
  forall m, (m < length l')%nat -> time (map fst (firstn m l')) <= T.
Proof.
  induction k as [|k IH]; intros l tn y Tn Hl; rewrite approx_run_eq; unfold rev'; rewrite <- !rev_alt;
    (destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q; [cbn [snd]; rewrite length_rev; exact Hl|]); [cbn [snd]; rewrite length_rev; exact Hl|].
  apply not_true_iff_false in Q. rewrite Qle_bool_iff, Tn in Q. apply Qnot_le_lt, Qlt_le_weak in Q.
  destruct next_step as [[s y']|] eqn:St; [|cbn [snd]; rewrite length_rev; exact Hl].
  apply next_step_run, proj2, step_exp_range in St. apply IH; cbn [rev].
  - rewrite map_app. apply time_step; [exact St|exact Tn].
  - intros m Hm. cbn [length] in Hm. rewrite firstn_app, length_rev. replace (m - length l)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. destruct (Nat.eq_dec m (length l)) as [->|]; [|apply Hl; lia].
    rewrite <- length_rev, firstn_all. exact Q.
Qed.

Theorem approx_run_reaches_bounded N eps : (1 <= N <= Nmax)%nat -> 0 <= T -> 0 < eps -> exists w j k, (0 <= w)%Z /\
  let l := snd (approx_run (ivp := ivp) D T w N j k nil 0%Z (ball_y0 D w)) in
  T <= time (map fst l) /\
  forall m i, (m <= length l)%nat -> (i < S d)%nat -> diam w (tuple_nth i (last_ball (ball_y0 D w) (firstn m l)) (bt_zero w)) <= eps.
Proof.
  intros HN' T0 e0. destruct (params_large eps e0) as [c0 Hc]. set (j := Z.max 0 c0). set (w := (c0 + j)%Z).
  destruct (Hc w N j HN' ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 [SC Sm]].
  set (k := Z.to_nat (Qceiling (T * e2 w))). exists w, j, k. split; [exact w0|]. intros l. split.
  - pose proof (steps_time w N j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    assert (Rt : fst (approx_run (ivp := ivp) D T w N j k nil 0%Z (ball_y0 D w)) = true).
    { apply steps_reach; try reflexivity; [exact w0|lia|exact SC|].
      change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
      apply (Qmult_le_r _ _ (e2 w)); [apply e2_pos, w0|]. rewrite <- Qmult_assoc, h_e2, Qmult_1_r by exact w0.
      apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. }
    unfold l. destruct approx_run as [b l']. exact (St Rt).
  - intros m i Hm Hi.
    pose proof (approx_run_is_run (ivp := ivp) D T w N j ltac:(lia) k nil 0%Z (ball_y0 D w)
                  ltac:(intros q; rewrite firstn_nil; reflexivity) eq_refl m) as R. fold l in R.
    apply (Sm _ _ R T0); [|exact Hi].
    destruct m as [|m]; [exact T0|]. rewrite <- firstn_map, removelast_firstn by (rewrite length_map; lia). rewrite firstn_map.
    apply (steps_before w N j k nil 0%Z (ball_y0 D w)); [reflexivity|cbn [length]; lia|exact Hm].
Qed.

Fixpoint attempt m (w j : Z) : Z * Z :=
  match m with O => (w, j) | S m' => attempt m' (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) end.

Lemma next_j_range w j : (j <= next_j (Nmax := Nmax) w j <= j + 1)%Z.
Proof. unfold next_j. destruct Nat.eqb; lia. Qed.

Lemma grow w : (20 <= w)%Z -> (w + 10 <= 3 * w / 2)%Z.
Proof. intros W. apply Z.div_le_lower_bound; lia. Qed.

Lemma attempt_range m : forall w j, (20 <= w)%Z ->
  (w + 10 * Z.of_nat m <= fst (attempt m w j))%Z /\ (j <= snd (attempt m w j) <= j + Z.of_nat m)%Z.
Proof.
  induction m as [|m IH]; intros w j W; cbn [attempt]; [cbn [fst snd]; lia|].
  pose proof (grow w W). pose proof (next_j_range w j).
  destruct (IH (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia)) as [Q1 Q2]. lia.
Qed.

Lemma attempt_j m p : forall w j, (20 <= w)%Z -> (3 * Z.of_nat Nmax <= w + 10 * Z.of_nat p)%Z ->
  (j + Z.of_nat m <= snd (attempt (p + m) w j))%Z.
Proof.
  induction p as [|p IH]; intros w j W Hp.
  - cbn [Nat.add]. revert w j W Hp. induction m as [|m IHm]; intros w j W Hp; cbn [attempt]; [cbn [snd]; lia|].
    pose proof (grow w W).
    assert (Ej : next_j (Nmax := Nmax) w j = (j + 1)%Z).
    { unfold next_j. replace (order Nmax w) with Nmax; [rewrite Nat.eqb_refl; reflexivity|].
      unfold order. pose proof (Z.div_le_upper_bound (- (2 * w)) 5 (- Z.of_nat Nmax) ltac:(lia) ltac:(lia)). lia. }
    rewrite Ej. specialize (IHm (3 * w / 2)%Z (j + 1)%Z ltac:(lia) ltac:(lia)). lia.
  - cbn [Nat.add attempt]. pose proof (grow w W). pose proof (next_j_range w j).
    specialize (IH (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma raise_prec_reach k wmax m : forall i D' w j, (20 <= w)%Z -> (m <= i)%nat ->
  (let '(w', j') := attempt m w j in (w' <= wmax)%Z /\
     fst (approx_run (ivp := ivp) D T w' (order Nmax w') j' k nil 0%Z (ball_y0 D w')) = true) ->
  T <= time (map fst (snd (raise_prec (ivp := ivp) D D' T k wmax i w j))).
Proof.
  induction m as [|m IH]; intros i D' w j W Hi Hm.
  - cbn [attempt] in Hm. destruct Hm as [_ R].
    pose proof (steps_time w (order Nmax w) j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    destruct i; cbn [raise_prec]; cbv zeta; rewrite (approx_run_order D) by apply order_le;
      destruct approx_run as [b l]; cbn [fst] in R; subst b; exact (St eq_refl).
  - destruct i as [|i]; [lia|]. cbn [attempt] in Hm. pose proof (grow w W) as Gr.
    pose proof (proj1 (attempt_range m (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia))) as Rg.
    pose proof (steps_time w (order Nmax w) j k nil 0%Z (ball_y0 D w) (Qeq_refl 0)) as St.
    cbn [raise_prec]. cbv zeta. rewrite (approx_run_order D) by apply order_le.
    destruct (approx_run D T w _ _ k nil 0 (ball_y0 D w)) as [[|] l]; cbn [orb]; [exact (St eq_refl)|].
    assert (Lw : (3 * w / 2 <= wmax)%Z) by (destruct (attempt m _ _) as [w' j']; cbn [fst] in Rg; lia).
    destruct (Z.leb_spec wmax w) as [Hw|Hw]; [lia|]. rewrite Z.min_r by exact Lw.
    apply IH; [lia|lia|exact Hm].
Qed.

Theorem solver_reaches_bounded : exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat ->
  T <= time (snd (choose_steps D T k wmax)).
Proof.
  destruct (params_large 1 eq_refl) as [c0 Hc]. set (w := start_prec (ivp := ivp) D T).
  assert (W : (20 <= w)%Z) by (unfold w, start_prec; lia).
  set (m := (Nmax + Z.to_nat c0)%nat).
  pose proof (attempt_range m w 0 W) as Rg. pose proof (attempt_j (Z.to_nat c0) Nmax w 0 W ltac:(lia)) as Rj. fold m in Rj.
  destruct (attempt m w 0) as [w' j'] eqn:Ea. cbn [fst snd] in Rg, Rj.
  assert (ON : (1 <= order Nmax w' <= Nmax)%nat) by (split; [apply order_pos; [exact HN|lia]|apply order_le]).
  destruct (Hc w' (order Nmax w') j' ON ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 [SC _]].
  exists w', (Z.to_nat (Qceiling (T * e2 w'))). intros wmax k Hw Hk.
  assert (Es : snd (choose_steps (ivp := ivp) D T k wmax) = map fst (snd (solve (ivp := ivp) D T k wmax)))
    by (unfold choose_steps; destruct solve; reflexivity).
  rewrite Es. unfold solve. fold w. rewrite Z.max_r, Z.min_l by lia.
  apply (raise_prec_reach k wmax m); [exact W|lia|]. rewrite Ea. split; [exact Hw|].
  apply steps_reach; try reflexivity; [exact w0|apply order_le|exact SC|].
  change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
  apply (Qmult_le_r _ _ (e2 w')); [apply e2_pos; lia|]. rewrite <- Qmult_assoc, h_e2, Qmult_1_r by lia.
  apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia.
Qed.
End Reach.

Section Reaches.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)}
  `{BB : !BoundedRounding (CR := CR) (E := Ev) (Bt := Bt)} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{AR : !ApproxRounded (CR := CR) (E := Ev) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)}.

Lemma bounded_solution {N} (D : ivp_data (E := Ev) ivp N) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists B, forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
    CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).
Proof.
  intros HY.
  destruct (differentiable_bounded _ _ _ _ (snd HY)) as [B [_ HB]].
  exists B. intros t It i Hi. rewrite (tuple_nth_default (Y t) i zero (vzero (CR := CR))) by lia.
  assert (Hi' : (i < S d)%nat) by lia.
  exact (CRle_trans _ _ _ (norm_le_max_norm (CR := CR) (Y t) i Hi') (HB t It)).
Qed.

(* if the solution exists on [0, T], then for every order N >= 1 there are w, j and k such that
   the run reaches T, and the diameters of all its balls are at most eps *)
Theorem approx_run_reaches {N} (D : ivp_data (E := Ev) ivp N) (Y : CRcarrier CR -> @tuple (S d) Ev) (T eps : Q) :
  (1 <= N)%nat -> 0 <= T -> 0 < eps ->
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w j k, (0 <= w)%Z /\
    let l := snd (approx_run (Bt := Bt) D T w N j k nil 0%Z (ball_y0 D w)) in
    T <= time (map fst l) /\
    forall m i, (m <= length l)%nat -> (i < S d)%nat ->
      bt_diam w (tuple_nth i (last_ball (ball_y0 D w) (firstn m l)) (bt_zero w)) <= eps.
Proof.
  intros HN T0 e0 HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (approx_run_reaches_bounded D HN Y T B HY HB N eps (conj HN (le_n N)) T0 e0).
Qed.

Context {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

Lemma run_extends (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists c, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c <= (j + 2) * Z.of_nat N)%Z -> (c + j <= w)%Z ->
    forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
    exists s y', srun D w N j (ss ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  intros HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (run_extends_bounded D HN Y T B HY HB).
Qed.

Theorem solver_reaches (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> T <= time (snd (choose_steps D T k wmax)).
Proof.
  intros HY. destruct (bounded_solution D Y T HY) as [B HB].
  exact (solver_reaches_bounded D HN Y T B HY HB).
Qed.

Theorem solution_iff_reaches (HN : (1 <= Nmax)%nat) (T : Q) : 0 < T ->
  let sol := { Y : CRcarrier CR -> @tuple (S d) Ev &
    ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y } in
  let reached := exists wmax k, T <= time (snd (choose_steps D T k wmax)) in
  (sol -> reached) * (reached -> sol).
Proof.
  intros T0 sol reached.
  assert (Sd : forall wmax k, T <= time (snd (choose_steps D T k wmax)) -> sol).
  { intros wmax k R. pose proof (solve_correct (Bt := Bt) D T k wmax) as C. unfold choose_steps in R.
    destruct (solve D T k wmax) as [w l]. cbn [snd] in R.
    destruct C as [Y [HY _]].
    { destruct l; [|cbn [length]; lia]. exfalso. change (T <= 0) in R. lra. }
    exists Y. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ HY); try reflexivity.
    apply archimedean.Qle, R. }
  split.
  - intros [Y HY]. destruct (solver_reaches HN Y T HY) as [w0 [k0 HR]].
    exists w0, k0. apply HR; [apply Z.le_refl|apply le_n].
  - intros R.
    destruct (constructive_indefinite_ground_description_nat
      (fun n => T <= time (snd (choose_steps D T n (Z.of_nat n))))) as [n Hn].
    + intros n. destruct (Qlt_le_dec (time (snd (choose_steps D T n (Z.of_nat n)))) T); [right; lra|left; auto].
    + destruct R as [wmax [k R]]. destruct (Sd wmax k R) as [Y HY].
      destruct (solver_reaches HN Y T HY) as [w0 [k0 HR]].
      exists (Nat.max (Z.to_nat w0) k0). apply HR; lia.
    + exact (Sd _ _ Hn).
Qed.
End Reaches.

Corollary solver_reaches_real {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax) (HN : (1 <= Nmax)%nat)
  (Y : BR -> @tuple (S d) BR) (T : Q) :
  ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> T <= time (snd (choose_steps (Bt := ball) D T k wmax)).
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := ball) D HN Y T). Qed.
