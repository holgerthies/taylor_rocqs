(*
   Bounded rounding, and bounds of balls

   The only assumption on the operations on balls is that their rounding errors are bounded.
   The operations are repeated on bounds of balls.

   Definitions:
     bounded_by w b c d == all points of b have norm at most c, and its diameter is at
         most d
     rounded K w b c d == the same up to an error of K (1 + c + d) 2^-w
     BoundedRounding == the results of the operations are rounded in this sense
     maj, Maj B A C == bounds for a ball computed from balls of diameter at most r <= 1:
         norm of the points at most B + C 2^-w and diameter at most A r + C 2^-w
     bounded w r b x == the bound x holds for the ball b

   Instances:
     real_rounding == the rounding errors of the fixed-point balls are bounded

   Main results:
     bE_add, bE_mul, bE_act, bE_norm : the operations on bounds are bounds for the
         operations on balls
*)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean normedspace ball.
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
  unfold rounding.bounded_by, sup. cbn [bt_diam real_ball_ops inbE real_ball_sound]. set (P := Z.to_pos (Z.shiftl 1 w)). split.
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
    rewrite Z.abs_mul in Hs. unfold rounding.rounded. rewrite real_bounded_by. unfold sup. cbn [m e bmul]. fold X.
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
Local Notation real_bounded := (rounding.bounded (CR := CR) (E := CRcarrier CR) (Bt := ball)).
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
  intros [[? [? ?]] Ha] [[? [? ?]] Hb]. unfold rounding.bounded, maj_max; cbn [mc mr mu].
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

