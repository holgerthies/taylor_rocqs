(* The solver reaches every time up to which the solution exists and is bounded, for balls
   Bt over a normed algebra E and coefficients C (ballsolver.v); real balls are an instance.

   The only assumption on the ball operations is that their rounding errors are bounded
   (BoundedRounding): an operation loses at most K 2^-w times 1 + the size of its result.
   A ball b at precision w is bounded by x = (mc, mr, mu) if |center| <= mc + mu 2^-w and
   radius <= mr + mu 2^-w.  Bounds of the results of the ball operations are computed by the
   same operations on bounds (maj_rawRing), so the generic polynomial functions on bounds
   bound the ball computations (transfer.v). *)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass ConstructiveEpsilon.
From Stdlib Require Import ConstructiveReals ConstructiveMinMax.
Require Import tuple algebra archimedean powers formalsolution polynomial polyivp transfer normedspace.
Require Import derivative odesolution polystep ball breal ballstep ballsolver ballreal.
Require Import odecorrect.
Local Open Scope Q_scope.

(* the rationals as an instance of the algebra classes *)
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

(* the rounding unit 2^-w *)
Definition ulp (w : Z) : Q := 1 # Z.to_pos (Z.shiftl 1 w).

(* the size of a ball at precision w: a bound for the norm of the center, and the radius *)
Class BallSize (Bt : Type) := { bt_center : Z -> Bt -> Q; bt_radius : Z -> Bt -> Q }.

(* center <= c and radius <= r, up to an error of K units 2^-w, relative to 1 + c + r *)
Definition rounded {Bt} `{BallSize Bt} (K : Q) (w : Z) (b : Bt) (c r : Q) : Prop :=
  0 <= bt_radius w b /\ bt_center w b <= c + K * (1 + c + r) * ulp w /\ bt_radius w b <= r + K * (1 + c + r) * ulp w.

#[global] Instance real_ball_size : BallSize ball :=
  {| bt_center := fun w b => Z.abs (m b) # Z.to_pos (Z.shiftl 1 w); bt_radius := fun w b => e b # Z.to_pos (Z.shiftl 1 w) |}.

(* the operations have bounded rounding errors, with a constant bt_loss independent of the
   precision; c, r are the bounds from |x + y| <= |x| + |y| and |x y| <= |x| |y| *)
Class BoundedRounding (Bt : Type) `{BO : BallOps Bt} `{BZ : BallSize Bt} := {
  bt_loss : Q;
  center_nonneg w b : 0 <= bt_center w b;
  zero_rounded w : (0 <= w)%Z -> rounded 0 w (bt_zero w) 0 0;
  one_rounded w : (0 <= w)%Z -> rounded bt_loss w (bt_one w) 1 0;
  add_rounded w a b : (0 <= w)%Z -> 0 <= bt_radius w a -> 0 <= bt_radius w b ->
    rounded bt_loss w (bt_add w a b) (bt_center w a + bt_center w b) (bt_radius w a + bt_radius w b);
  mul_rounded w a b : (0 <= w)%Z -> 0 <= bt_radius w a -> 0 <= bt_radius w b ->
    rounded bt_loss w (bt_mul w a b) (bt_center w a * bt_center w b)
      (bt_center w a * bt_radius w b + bt_radius w a * bt_center w b + bt_radius w a * bt_radius w b);
  act_rounded w (a : ball) b : (0 <= w)%Z -> 0 <= bt_radius w a -> 0 <= bt_radius w b ->
    rounded bt_loss w (bt_act w a b) (bt_center w a * bt_center w b)
      (bt_center w a * bt_radius w b + bt_radius w a * bt_center w b + bt_radius w a * bt_radius w b);
  norm_rounded w b : (0 <= w)%Z -> 0 <= bt_radius w b -> rounded bt_loss w (bt_norm w b) (bt_center w b) (bt_radius w b);
  widen_rounded w b r : (0 <= w)%Z -> (0 <= r)%Z -> 0 <= bt_radius w b ->
    rounded bt_loss w (bt_widen w b r) (bt_center w b) (bt_radius w b + inject_Z r * ulp w) }.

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

(* an integer z <= X 2^-w + j is a size of at most X 4^-w + j 2^-w *)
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

(* exact results *)
Lemma rounded_exact {Bt} `{BallSize Bt} K w (b : Bt) c r : 0 <= K -> 0 <= c -> 0 <= r -> 0 <= bt_radius w b ->
  bt_center w b <= c -> bt_radius w b <= r -> rounded K w b c r.
Proof.
  intros. assert (0 <= K * (1 + c + r) * ulp w) by (repeat apply Qmult_le_0_compat; try lra; discriminate).
  repeat split; auto; lra.
Qed.

(* products of integer sizes *)
Lemma round_product w (w0 : (0 <= w)%Z) ma mb ea eb c r : (0 <= ma)%Z -> (0 <= mb)%Z -> (0 <= ea)%Z -> (0 <= eb)%Z ->
  let P := Z.to_pos (Z.shiftl 1 w) in
  (Z.shiftl 1 w * c <= ma * mb + 2 * Z.shiftl 1 w)%Z ->
  (Z.shiftl 1 w * r <= ma * eb + mb * ea + ea * eb + 3 * Z.shiftl 1 w)%Z ->
  let C := (ma # P) * (mb # P) in let R := (ma # P) * (eb # P) + (ea # P) * (mb # P) + (ea # P) * (eb # P) in
  c # P <= C + 4 * (1 + C + R) * ulp w /\ r # P <= R + 4 * (1 + C + R) * ulp w.
Proof.
  intros Ma Mb Ea Eb P Hc Hr C R.
  pose proof (size_nonneg w _ Ma). pose proof (size_nonneg w _ Mb). pose proof (size_nonneg w _ Ea). pose proof (size_nonneg w _ Eb). fold P in H, H0, H1, H2.
  assert (C0 : 0 <= C) by (apply Qmult_le_0_compat; auto).
  assert (R0 : 0 <= R) by (repeat apply Qplus_le_0; unfold R; repeat (apply (Qle_trans _ (0 + 0)); [discriminate|apply Qplus_le_compat]); apply Qmult_le_0_compat; auto).
  rewrite <- (Qplus_assoc 1).
  split; [apply (round_size w w0 _ _ 2 _ _ _ Hc)|apply (round_size w w0 _ _ 3 _ _ _ Hr)]; try discriminate; try lra;
    unfold C, R, P; rewrite ?inject_Z_plus, ?inject_Z_mult, !(size_ulp w); apply Qle_lteq; right; ring.
Qed.

Lemma bmul_rounded w a b : (0 <= w)%Z -> 0 <= bt_radius w a -> 0 <= bt_radius w b ->
  rounded 4 w (bmul w a b) (bt_center w a * bt_center w b)
    (bt_center w a * bt_radius w b + bt_radius w a * bt_center w b + bt_radius w a * bt_radius w b).
Proof.
  intros w0 Ha Hb. cbn [bt_center bt_radius real_ball_size] in *.
  apply size_nonneg_inv in Ha, Hb.
  set (X := (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)%Z). assert (X0 : (0 <= X)%Z) by (unfold X; nia).
  pose proof (shr_up_spec w w0 X). pose proof (shr_up_lt w w0 X). pose proof (shr_abs w w0 (m a * m b)) as Hs. pose proof (shiftl_pos w w0).
  unfold rounded. cbn [bt_center bt_radius real_ball_size m e bmul]. fold X.
  split; [apply size_nonneg; nia|].
  apply (round_product w w0 _ _ _ _ _ _ (Z.abs_nonneg _) (Z.abs_nonneg _) Ha Hb); [rewrite Z.abs_mul in Hs; lia|fold X; lia].
Qed.

(* sums of integer sizes are exact *)
Lemma size_add w x y : Qeq ((x + y)%Z # Z.to_pos (Z.shiftl 1 w)) ((x # Z.to_pos (Z.shiftl 1 w)) + (y # Z.to_pos (Z.shiftl 1 w))).
Proof. rewrite !size_ulp, inject_Z_plus. ring. Qed.

Lemma size_le w x y : (x <= y)%Z -> x # Z.to_pos (Z.shiftl 1 w) <= y # Z.to_pos (Z.shiftl 1 w).
Proof. intros. unfold QArith_base.Qle. cbn [Qnum Qden]. nia. Qed.

#[global] Instance real_rounding : BoundedRounding ball.
Proof.
  refine {| bt_loss := 4 |}; cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen real_ball_ops].
  - intros w b. apply size_nonneg, Z.abs_nonneg.
  - intros w w0. apply rounded_exact; discriminate.
  - intros w w0. apply rounded_exact; try discriminate. cbn [bt_center real_ball_size bone m].
    rewrite Z.abs_eq by (pose proof (shiftl_pos w w0); lia). rewrite size_ulp, Qmult_comm, ulp_p by auto. apply Qle_refl.
  - intros w a b w0 Ha Hb. cbn [bt_center bt_radius real_ball_size badd m e] in *.
    apply rounded_exact; cbn [bt_center bt_radius real_ball_size badd m e]; rewrite <- ?size_add; try discriminate;
      try apply size_nonneg; try apply size_le; try (apply size_nonneg_inv in Ha, Hb); lia.
  - intros w a b w0. apply bmul_rounded, w0.
  - intros w a b w0. apply bmul_rounded, w0.
  - intros w b w0 Hb. cbn [bt_radius real_ball_size] in Hb.
    apply rounded_exact; cbn [bt_center bt_radius real_ball_size babs m e]; try discriminate; auto;
      try apply size_nonneg; try apply size_le; rewrite ?Z.abs_idemp; lia.
  - intros w b r w0 r0 Hb. cbn [bt_radius real_ball_size] in *. apply size_nonneg_inv in Hb.
    assert (0 <= inject_Z r * ulp w) by (apply Qmult_le_0_compat; [change 0 with (inject_Z 0); rewrite <- Zle_Qle; exact r0|discriminate]).
    pose proof (size_nonneg w _ Hb). pose proof (size_nonneg w _ (Z.abs_nonneg (m b))).
    apply rounded_exact; cbn [bt_center bt_radius real_ball_size m e]; auto; try discriminate; try lra.
    + apply size_nonneg. lia.
    + rewrite size_add, (size_ulp w r). apply Qle_refl.
Defined.

(* bounds *)
Record maj := Maj { mc : Q; mr : Q; mu : Q }.

#[global] Instance maj_setoid : Setoid maj.
Proof. exists (@eq maj). split; auto. intros a b c -> ->; auto. Defined.

(* the operations on bounds, for a loss of at most K units: maj_round adds the rounding error *)
Section MajOps.
Variable K : Q.

Definition maj_round x := Maj (mc x) (mr x) (mu x + K * (1 + mc x + mr x + 2 * mu x)).
Definition maj_add a b := maj_round (Maj (mc a + mc b) (mr a + mr b) (mu a + mu b)).
Definition maj_mul a b := maj_round (Maj (mc a * mc b) (mc a * mr b + mr a * mc b + mr a * mr b)
  (2 * (mu a * (mc b + mr b) + (mc a + mr a) * mu b) + 3 * (mu a * mu b))).
Definition maj_max a b := Maj (Qmax (mc a) (mc b)) (Qmax (mr a) (mr b)) (Qmax (mu a) (mu b)).
Definition cst (a : Q) := maj_round (Maj a 0 0).

Definition maj_rawRing : @RawRing maj _ :=
  {| zero := Maj 0 0 0; one := cst 1; add := maj_add; mul := maj_mul |}.
Definition maj_rawRingWithOpp : @RawRingWithOpp maj _ maj_rawRing := {| opp := fun a => a |}.
(* inv_approx and upper are not used by the balls *)
Definition maj_rawFieldOps : @RawFieldOps maj _ _ maj_rawRingWithOpp :=
  {| inject_Q := fun q => cst (Qabs q); abs := maj_round; max := maj_max;
     inv_approx := fun a => a; upper := fun _ => O |}.
End MajOps.

Definition bounded {Bt} `{BallSize Bt} w (b : Bt) (x : maj) : Prop :=
  (0 <= mc x /\ 0 <= mr x /\ 0 <= mu x) /\ 0 <= bt_radius w b /\
  bt_center w b <= mc x + mu x * ulp w /\ bt_radius w b <= mr x + mu x * ulp w.

Lemma bounded_weaken {Bt} `{BallSize Bt} w (b : Bt) x y : bounded w b x ->
  mc x <= mc y -> mr x <= mr y -> mu x <= mu y -> bounded w b y.
Proof.
  intros [[? [? ?]] [? [Hc Hr]]] ? ? ?. assert (0 < ulp w) by reflexivity.
  assert (mu x * ulp w <= mu y * ulp w) by (apply Qmult_le_compat_r; lra). repeat split; lra.
Qed.

(* the operations on bounds bound the operations on balls *)
Section Bounded.
Context {Bt : Type} `{BB : BoundedRounding Bt}.
Variable K : Q.
Hypothesis HK : Qabs bt_loss <= K.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.

Lemma loss_le : bt_loss <= K /\ 0 <= K.
Proof. pose proof (Qle_Qabs bt_loss). pose proof (Qabs_nonneg bt_loss). lra. Qed.

Lemma bounded_round {X} `{BallSize X} k (b : X) c r x : rounded k w b c r -> k <= K -> 0 <= c -> 0 <= r ->
  0 <= mc x -> 0 <= mr x -> 0 <= mu x -> c <= mc x + mu x * ulp w -> r <= mr x + mu x * ulp w -> bounded w b (maj_round K x).
Proof.
  intros [Rb [Rc Rr]] Hk ? ? ? ? ? Hc Hr. pose proof (ulp_bounds w) as [u0 u1]. destruct loss_le as [_ K0].
  assert (mu x * ulp w <= mu x * 1) by (apply Qmult_le_l'; lra).
  assert (E1 : k * (1 + c + r) <= K * (1 + mc x + mr x + 2 * mu x)).
  { apply (Qle_trans _ (K * (1 + c + r))); [apply Qmult_le_compat_r; lra|apply Qmult_le_l'; lra]. }
  assert (k * (1 + c + r) * ulp w <= K * (1 + mc x + mr x + 2 * mu x) * ulp w) by (apply Qmult_le_compat_r; lra).
  assert (0 <= K * (1 + mc x + mr x + 2 * mu x)) by (apply Qmult_le_0_compat; lra).
  unfold bounded, maj_round. cbn [mc mr mu]. rewrite !Qmult_plus_distr_l. repeat split; lra.
Qed.

(* the size of a product, in Q *)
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

Lemma bE_zero : bounded w (bt_zero w) (Maj 0 0 0).
Proof. destruct (zero_rounded w w0) as [? [? ?]]. unfold bounded. cbn [mc mr mu]. repeat split; lra. Qed.

Lemma bE_one : bounded w (bt_one w) (cst K 1).
Proof. apply (bounded_round _ _ _ _ _ (one_rounded w w0)); cbn [mc mr mu]; try apply loss_le; lra. Qed.

Lemma bE_add (a b : Bt) x y : bounded w a x -> bounded w b y -> bounded w (bt_add w a b) (maj_add K x y).
Proof.
  intros [[? [? ?]] [Ea [? ?]]] [[? [? ?]] [Eb [? ?]]]. pose proof (center_nonneg w a). pose proof (center_nonneg w b).
  apply (bounded_round _ _ _ _ _ (add_rounded w a b w0 Ea Eb)); cbn [mc mr mu]; try apply loss_le; lra.
Qed.

Lemma prod_bounded {X} `{BallSize X} (a : X) (b z : Bt) x y : 0 <= bt_center w a -> bounded w a x -> bounded w b y ->
  rounded bt_loss w z (bt_center w a * bt_center w b)
    (bt_center w a * bt_radius w b + bt_radius w a * bt_center w b + bt_radius w a * bt_radius w b) ->
  bounded w z (maj_mul K x y).
Proof.
  intros Ca [[? [? ?]] [Ea [? ?]]] [[? [? ?]] [Eb [? ?]]] Hz. pose proof (center_nonneg w b) as Cb. pose proof (ulp_bounds w) as [u0 u1].
  destruct (mul_bound (ulp w) (mc x) (mc y) (mr x) (mr y) (mu x) (mu y) _ _ _ _ (Qlt_le_weak _ _ u0) u1
    ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) Ca Cb Ea Eb ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto)) as [M1 M2].
  assert (N : forall s t, 0 <= s -> 0 <= t -> 0 <= s + t) by (intros; lra).
  apply (bounded_round _ _ _ _ _ Hz); cbn [mc mr mu]; try apply loss_le; auto;
    repeat (apply N || apply Qmult_le_0_compat); auto; discriminate.
Qed.

Lemma bE_mul (a b : Bt) x y : bounded w a x -> bounded w b y -> bounded w (bt_mul w a b) (maj_mul K x y).
Proof.
  intros Ha Hb. apply (prod_bounded a b _ _ _ (center_nonneg w a) Ha Hb).
  apply mul_rounded; [exact w0|apply Ha|apply Hb].
Qed.

Lemma bE_act (a : ball) (b : Bt) x y : bounded w a x -> bounded w b y -> bounded w (bt_act w a b) (maj_mul K x y).
Proof.
  intros Ha Hb. apply (prod_bounded a b _ _ _ (center_nonneg w a) Ha Hb).
  apply act_rounded; [exact w0|apply Ha|apply Hb].
Qed.

Lemma bE_norm (b : Bt) x : bounded w b x -> bounded w (bt_norm w b) (maj_round K x).
Proof.
  intros [[? [? ?]] [Eb [? ?]]].
  apply (bounded_round _ _ _ _ _ (norm_rounded w b w0 Eb)); try apply loss_le; auto; apply center_nonneg.
Qed.
End Bounded.

(* real balls: the operations of ball_rawFieldOps *)
Section BoundedReal.
Variable K : Q.
Hypothesis K4 : 4 <= K.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.

Lemma real_loss : Qabs (bt_loss (Bt := ball)) <= K.
Proof. exact K4. Qed.

Lemma bounded_max (a b : ball) x y : bounded w a x -> bounded w b y -> bounded w (bmax a b) (maj_max x y).
Proof.
  intros [[? [? ?]] [Ea [Ca Ra]]] [[? [? ?]] [Eb [Cb Rb]]]. unfold bounded, maj_max; cbn [mc mr mu].
  pose proof (ulp_bounds w) as [u0 _].
  assert (M : forall s t s' t' : Q, s <= s' -> t <= t' -> s + t * ulp w <= s' + t' * ulp w)
    by (intros; assert (t * ulp w <= t' * ulp w) by (apply Qmult_le_compat_r; lra); lra).
  cbn [bt_center bt_radius real_ball_size bmax m e] in *. apply size_nonneg_inv in Ea, Eb.
  repeat split; try (apply Q.max_le_iff; lra); [apply size_nonneg; lia| |].
  - destruct (Z.max_spec (m a) (m b)) as [[_ ->]|[_ ->]].
    + eapply Qle_trans; [apply Cb|]. apply M; [apply Q.le_max_r|apply Q.le_max_r].
    + eapply Qle_trans; [apply Ca|]. apply M; [apply Q.le_max_l|apply Q.le_max_l].
  - destruct (Z.max_spec (e a) (e b)) as [[_ ->]|[_ ->]].
    + eapply Qle_trans; [apply Rb|]. apply M; [apply Q.le_max_r|apply Q.le_max_r].
    + eapply Qle_trans; [apply Ra|]. apply M; [apply Q.le_max_l|apply Q.le_max_l].
Qed.

Lemma of_Q_rounded q : rounded 4 w (of_Q w q) (Qabs q) 0.
Proof.
  pose proof (Qabs_nonneg q) as A0. pose proof (p_ge1 w w0). pose proof (ulp_p w w0) as E. pose proof (ulp_bounds w) as [u0 _].
  assert (0 <= Qabs q * ulp w) by (apply Qmult_le_0_compat; lra).
  unfold rounded. cbn [bt_center bt_radius real_ball_size of_Q m e]. rewrite !(size_ulp w).
  change (inject_Z 1) with 1. repeat split; [lra| |lra].
  pose proof (Qfloor_le (q * inject_Z (Z.shiftl 1 w))) as F1. pose proof (Qlt_floor (q * inject_Z (Z.shiftl 1 w))) as F2.
  set (f := Qfloor _) in *. set (p := inject_Z (Z.shiftl 1 w)) in *. rewrite inject_Z_plus in F2. change (inject_Z 1) with 1 in F2.
  change (inject_Z (Z.abs f)) with (Qabs (inject_Z f)).
  assert (B : Qabs (inject_Z f) <= Qabs q * p + 1).
  { apply Qabs_Qle_condition. destruct (Qlt_le_dec q 0) as [L|L]; [rewrite Qabs_neg by lra|rewrite Qabs_pos by lra]; split; nra. }
  assert (Qabs (inject_Z f) * ulp w <= (Qabs q * p + 1) * ulp w) by (apply Qmult_le_compat_r; lra).
  assert (Qeq ((Qabs q * p + 1) * ulp w) (Qabs q + ulp w)) by (transitivity (Qabs q * (ulp w * p) + ulp w); [ring|rewrite E; ring]).
  lra.
Qed.

Lemma sup_bounded b x : bounded w b x -> sup w b <= mc x + mr x + 2 * mu x.
Proof.
  intros [[? [? ?]] [? [C R]]]. pose proof (ulp_bounds w) as [u0 u1]. unfold sup. rewrite size_add.
  cbn [bt_center bt_radius real_ball_size] in *.
  assert (mu x * ulp w <= mu x * 1) by (apply Qmult_le_l'; lra). lra.
Qed.
End BoundedReal.

(* the bounds of the centers, and of centers plus radii, are the same functions on Q
   (for computations with nonnegative rational constants) *)
Section Exact.
Variable K : Q.
#[local] Instance maj_ring1 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp1 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops1 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.
Definition Rc (x : maj) (q : Q) := mc x == q.
Definition Rcr (x : maj) (q : Q) := mc x + mr x == q.

Lemma Rc_ops : Rc zero zero /\ Rc one one /\
  (forall a b a' b', Rc a b -> Rc a' b' -> Rc (add a a') (add b b')) /\
  (forall a b a' b', Rc a b -> Rc a' b' -> Rc (mul a a') (mul b b')) /\
  (forall q, 0 <= q -> Rc (inject_Q q) (inject_Q q)).
Proof.
  unfold Rc; simpl; repeat split; try reflexivity; intros.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - apply Qabs_pos; auto.
Qed.

Lemma Rcr_ops : Rcr zero zero /\ Rcr one one /\
  (forall a b a' b', Rcr a b -> Rcr a' b' -> Rcr (add a a') (add b b')) /\
  (forall a b a' b', Rcr a b -> Rcr a' b' -> Rcr (mul a a') (mul b b')) /\
  (forall q, 0 <= q -> Rcr (inject_Q q) (inject_Q q)).
Proof.
  unfold Rcr; simpl; repeat split; try reflexivity; intros.
  - rewrite <- H, <- H0; ring.
  - rewrite <- H, <- H0; ring.
  - rewrite Qabs_pos; auto; ring.
Qed.
End Exact.

(* the radius bound grows at most linearly with the radii of the inputs *)
Section Scale.
Variable K : Q.
Hypothesis K0 : 0 <= K.
#[local] Instance maj_ring2 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp2 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops2 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.
Variable rho : Q.
Hypothesis rho0 : 0 <= rho.
Hypothesis rho1 : rho <= 1.

Definition Rs (x x' : maj) := 0 <= mc x /\ 0 <= mr x /\ 0 <= mu x /\ 0 <= mr x' /\
  mc x <= mc x' /\ mr x <= rho * mr x' /\ mu x <= mu x'.

Lemma scale_mul_r a1 d1 a2 d2 a1' d1' a2' d2' : 0 <= a1 -> 0 <= d1 -> 0 <= a2 -> 0 <= d2 ->
  0 <= d1' -> 0 <= d2' -> a1 <= a1' -> d1 <= rho * d1' -> a2 <= a2' -> d2 <= rho * d2' ->
  a1 * d2 + d1 * a2 + d1 * d2 <= rho * (a1' * d2' + d1' * a2' + d1' * d2').
Proof.
  intros. assert (T1 : a1 * d2 <= a1' * (rho * d2')) by (apply Qmult_le_compat_nonneg; lra).
  assert (T2 : d1 * a2 <= (rho * d1') * a2') by (apply Qmult_le_compat_nonneg; lra).
  assert (T3 : d1 * d2 <= (rho * d1') * (rho * d2')) by (apply Qmult_le_compat_nonneg; lra).
  assert (0 <= d1' * d2') by nra. assert (rho * rho <= rho) by nra.
  assert (T4 : rho * rho * (d1' * d2') <= rho * (d1' * d2')) by (apply Qmult_le_compat_r; lra).
  nra.
Qed.

Lemma scale_mul_u a1 d1 k1 a2 d2 k2 a1' d1' k1' a2' d2' k2' : 0 <= a1 -> 0 <= d1 -> 0 <= k1 ->
  0 <= a2 -> 0 <= d2 -> 0 <= k2 -> 0 <= d1' -> 0 <= d2' ->
  a1 <= a1' -> d1 <= rho * d1' -> k1 <= k1' -> a2 <= a2' -> d2 <= rho * d2' -> k2 <= k2' ->
  2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) <=
  2 * (k1' * (a2' + d2') + (a1' + d1') * k2') + 3 * (k1' * k2').
Proof.
  intros. assert (d1 <= d1') by nra. assert (d2 <= d2') by nra.
  assert (T1 : k1 * (a2 + d2) <= k1' * (a2' + d2')) by (apply Qmult_le_compat_nonneg; lra).
  assert (T2 : (a1 + d1) * k2 <= (a1' + d1') * k2') by (apply Qmult_le_compat_nonneg; lra).
  assert (T3 : k1 * k2 <= k1' * k2') by (apply Qmult_le_compat_nonneg; lra).
  lra.
Qed.

Lemma Rs_round a b : Rs a b -> Rs (maj_round K a) (maj_round K b).
Proof.
  unfold Rs, maj_round. cbn [mc mr mu]. intros [? [? [? [? [? [? ?]]]]]].
  assert (mr a <= mr b) by nra.
  assert (0 <= K * (1 + mc a + mr a + 2 * mu a)) by (apply Qmult_le_0_compat; lra).
  assert (K * (1 + mc a + mr a + 2 * mu a) <= K * (1 + mc b + mr b + 2 * mu b)) by (apply Qmult_le_l'; lra).
  repeat split; lra.
Qed.

Lemma Rs_cst q : 0 <= q -> Rs (cst K q) (cst K q).
Proof. intros. apply Rs_round. unfold Rs. cbn [mc mr mu]. repeat split; lra. Qed.

Lemma Rs_ops : Rs zero zero /\ Rs one one /\
  (forall a b a' b', Rs a b -> Rs a' b' -> Rs (add a a') (add b b')) /\
  (forall a b a' b', Rs a b -> Rs a' b' -> Rs (mul a a') (mul b b')) /\
  (forall q, 0 <= q -> Rs (inject_Q q) (inject_Q q)).
Proof.
  split; [unfold Rs; simpl; repeat split; lra|]. split; [apply Rs_cst; discriminate|]. split; [|split].
  - intros a b a' b' H H'. apply Rs_round. unfold Rs in *. cbn [mc mr mu].
    repeat match goal with H : _ /\ _ |- _ => destruct H end. repeat split; lra.
  - intros a b a' b' H H'. apply Rs_round. unfold Rs in *. cbn [mc mr mu].
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    repeat split; try nra; try (apply scale_mul_r; lra); try (apply scale_mul_u; lra).
  - intros q _. apply Rs_cst, Qabs_nonneg.
Qed.
End Scale.

Lemma mrel_map_l {X Y Z} (R : X -> Y -> Prop) (S : Z -> X -> Prop) (f : X -> Z) n p q :
  (forall a b, R a b -> S (f a) a) -> mrel R n p q -> mrel S n (mpoly_map f p) p.
Proof. intros G. revert p q. induction n; simpl; [eauto|]. intros p q F. induction F; constructor; eauto. Qed.

Lemma mrel_map_2 {X Y Z1 Z2} (R : X -> Y -> Prop) (S : Z1 -> Z2 -> Prop) (f : X -> Z1) (g : X -> Z2) n p q :
  (forall a b, R a b -> S (f a) (g a)) -> mrel R n p q -> mrel S n (mpoly_map f p) (mpoly_map g p).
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

(* the radius after evaluating a Taylor polynomial: the Taylor polynomial of order N on
   balls at precision w, from polynomials already divided by k! with coefficients bounded by L, at a ball y with centers <= M and
   radii <= rho, at the step size 2^-s, widened by t units *)
Section TaylorRadius.
Context {Bt : Type} `{BB : BoundedRounding Bt}.
#[local] Existing Instance bt_setoid.
Variable K : Q.
Hypotheses (K4 : 4 <= K) (HK : Qabs bt_loss <= K).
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
Hypothesis HL : Forall2 (mrel (fun a b => 0 <= a /\ bounded w b (cst K a)) (S d)) L Lb.
Variables (y : @tuple (S d) Bt) (M rho : Q) (s : Z).
Hypotheses (M0 : 0 <= M) (rho0 : 0 <= rho) (rho1 : rho <= 1) (s0 : (0 <= s)%Z) (sw : (s <= w)%Z).
Hypothesis Hy : forall i, (i < S d)%nat -> bounded w (tuple_nth i y (bt_zero w)) (Maj M rho 0).

Let h := Qmake 1 (Z.to_pos (Z.shiftl 1 s)).
Let Lm := map (mpoly_map (cst K)) L.

(* the Taylor polynomial on Q at the point (x, ..., x) *)
Definition taylor_at (x : Q) := eval_poly (taylor_coeffs_with (fun _ c => c) L (cvec (S d) x)) h.

(* the rounding part, for radius 1 and step size 1 *)
Definition taylor_unit := eval_poly (taylor_coeffs_with (fun _ c => c) Lm (cvec (S d) (Maj M 1 0))) (Maj 1 0 0).
Definition taylor_round := mu taylor_unit + K * (4 + mc taylor_unit + mr taylor_unit + 2 * mu taylor_unit).

Lemma bounded_h : bounded w (B (Z.shiftl 1 (w - s)) 0) (Maj h 0 0).
Proof.
  unfold bounded, h. cbn [bt_center bt_radius real_ball_size m e mc mr mu]. rewrite !Z.shiftl_1_l.
  assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia). assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
  assert (E : (2 ^ w = 2 ^ (w - s) * 2 ^ s)%Z) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Z0 : Qeq (0 # Z.to_pos (2 ^ w)) 0) by reflexivity.
  repeat split; try lra; try discriminate.
  rewrite Z.abs_eq by (apply Z.pow_nonneg; lia).
  assert (Eh : Qeq (2 ^ (w - s) # Z.to_pos (2 ^ w)) (1 # Z.to_pos (2 ^ s))) by (unfold Qeq; cbn [Qnum Qden]; rewrite !Z2Pos.id by lia; lia).
  rewrite Eh. lra.
Qed.

(* the value of the Taylor polynomial on balls at the step size 2^-s *)
Definition taylor_ball := taylor_value_with (bt_act w) (fun _ c => c) Lb y (B (Z.shiftl 1 (w - s)) 0).

Lemma taylor_radius v : (0 <= v)%Z -> inject_Z v * ulp w <= 3 ->
  bt_radius w (bt_widen w taylor_ball v) <=
  rho * (taylor_at (M + 1) - taylor_at M) + inject_Z v * ulp w + taylor_round * ulp w.
Proof.
  intros v0 v2. assert (K0 : 0 <= K) by lra. pose proof (real_loss K K4) as KR.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  set (X := eval_poly (taylor_coeffs_with (fun _ c => c) Lm (cvec (S d) (Maj M rho 0))) (Maj h 0 0)).
  set (X1 := eval_poly (taylor_coeffs_with (fun _ c => c) Lm (cvec (S d) (Maj M 1 0))) (Maj h 0 0)).
  (* the ball result is bounded by X *)
  assert (BX : bounded w taylor_ball X).
  { unfold taylor_ball, taylor_value_with.
    apply (eval_poly_act_rel (bounded w) (bounded w) (bt_act w) mul); [apply bE_zero; auto|intros; apply bE_add; auto|intros; apply bE_act; auto| |apply bounded_h].
    apply (taylor_coeffs_with_rel (bounded w)); [apply bE_zero; auto|apply bE_one; auto|intros; apply bE_add; auto|intros; apply bE_mul; auto| | |].
    - intros k a b H. exact H.
    - apply (Forall2_mrel_map (fun a b => 0 <= a /\ bounded w b (cst K a))); [intros a b [_ H]; exact H|exact HL].
    - intros i Hi a b. rewrite (tuple_nth_indep y i a (bt_zero w)) by auto.
      unfold cvec. destruct (seq_to_tuple _ _) as [t T]. cbn [proj1_sig].
      rewrite (tuple_nth_indep t i b (Maj M rho 0)), T by auto. apply Hy; auto. }
  destruct (Rs_ops K K0 rho rho0 rho1) as [S0 [S1 [Sa [Sm SQ]]]].
  assert (Lr : Forall2 (mrel (Rs rho) (S d)) Lm Lm).
  { unfold Lm. clear -HL rho0 rho1 K0. induction HL; constructor; auto.
    eapply (mrel_map_2 (fun a b => 0 <= a /\ bounded w b (cst K a))); [|eauto].
    intros a' b' [A _]. apply Rs_cst; auto; lra. }
  assert (Ly : trel (Rs rho) (cvec (S d) (Maj M rho 0)) (cvec (S d) (Maj M 1 0))).
  { apply cvec_trel. unfold Rs; simpl; repeat split; lra. }
  (* scaling: the radius of X is at most rho times the one of X1, and the rounding part *)
  assert (SX : Rs rho X X1).
  { apply (eval_poly_rel (Rs rho)); auto; [|unfold Rs; simpl; repeat split; lra].
    apply (taylor_coeffs_with_rel (Rs rho)); auto. }
  assert (SU : Rs rho X taylor_unit).
  { apply (eval_poly_rel (Rs rho)); auto; [apply (taylor_coeffs_with_rel (Rs rho)); auto|].
    unfold Rs; simpl; repeat split; try lra.
    unfold h, QArith_base.Qle; simpl. rewrite Z.shiftl_1_l. assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia). lia. }
  (* the center bound of X1 and the center plus radius bound are the Taylor polynomials on Q *)
  assert (C : Rc X1 (taylor_at M)).
  { destruct (Rc_ops K) as [C0 [C1 [Ca [Cm CQ]]]].
    apply (eval_poly_rel Rc); auto; [|reflexivity].
    apply (taylor_coeffs_with_rel Rc); auto; [|apply cvec_trel; reflexivity].
    unfold Lm. clear -HL. induction HL; constructor; auto.
    eapply (mrel_map_l (fun a b => 0 <= a /\ bounded w b (cst K a))); [|eauto]. intros; reflexivity. }
  assert (CR : Rcr X1 (taylor_at (M + 1))).
  { destruct (Rcr_ops K) as [C0 [C1 [Ca [Cm CQ]]]].
    apply (eval_poly_rel Rcr); auto; [|unfold Rcr; cbn [mc mr]; ring].
    apply (taylor_coeffs_with_rel Rcr); auto; [|apply cvec_trel; reflexivity].
    unfold Lm. clear -HL. induction HL; constructor; auto.
    eapply (mrel_map_l (fun a b => 0 <= a /\ bounded w b (cst K a))); [|eauto]. intros; unfold Rcr, cst, maj_round; cbn [mc mr]; ring. }
  unfold Rc, Rcr in C, CR. destruct BX as [_ [BE [BC BR]]]. destruct SX as [_ [_ [_ [_ [_ [SX _]]]]]].
  destruct SU as [X0 [X2 [X3 [V0 [V1 [V2 V3]]]]]]. set (V := taylor_unit) in *.
  pose proof (ulp_bounds w) as [u0 u1].
  assert (E : Qeq (mr X1) (taylor_at (M + 1) - taylor_at M)) by (rewrite <- C, <- CR; ring).
  rewrite <- E.
  destruct (widen_rounded w taylor_ball v w0 v0 BE) as [_ [_ W]]. set (tu := inject_Z v * ulp w) in *.
  assert (tu0 : 0 <= tu) by (apply Qmult_le_0_compat; [change 0 with (inject_Z 0); rewrite <- Zle_Qle; exact v0|lra]).
  pose proof (center_nonneg w taylor_ball) as C0.
  set (ct := bt_center w taylor_ball) in *. set (rt := bt_radius w taylor_ball) in *.
  assert (U1 : mu X * ulp w <= mu V * ulp w) by (apply Qmult_le_compat_r; lra).
  assert (U2 : mu V * ulp w <= mu V * 1) by (apply Qmult_le_l'; lra).
  assert (V4 : mr X <= mr V) by nra.
  assert (LB : bt_loss * (1 + ct + (rt + tu)) <= K * (4 + mc V + mr V + 2 * mu V)).
  { apply (Qle_trans _ (K * (1 + ct + (rt + tu)))); [apply Qmult_le_compat_r; [apply (loss_le K HK)|lra]|apply Qmult_le_l'; lra]. }
  assert (bt_loss * (1 + ct + (rt + tu)) * ulp w <= K * (4 + mc V + mr V + 2 * mu V) * ulp w) by (apply Qmult_le_compat_r; lra).
  unfold taylor_round. fold V. rewrite Qmult_plus_distr_l. lra.
Qed.

End TaylorRadius.

(* relations R and U preserved by the operations are preserved by poly_M_with with the norms n1, n2;
   U relates the norm values *)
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

(* the Taylor polynomial of the solution at (x, ..., x) is within 2 h r of x *)
Section TaylorR.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := A)).
Local Close Scope Q_scope.
Local Open Scope algebra_scope.
Variables (d : nat) (g : @tuple (S d) (@mpoly A (S d))).

Lemma taylor_near N i (x h : A) : (i < S d)%nat -> 0 <= h ->
  let r := Rb d g (cvec (S d) x) (qpow 2 0) in
  embNat 2 * (h * r) <= 1 ->
  abs (eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv g) (poly_comp1 i) N) (cvec (S d) x)) h - x) <= embNat 2 * (h * r).
Proof.
  intros Hi h0 r Hq.
  assert (Ah : abs h == h) by (apply abs_pos; exact h0).
  assert (two : (embNat 2 : A) == 1 + 1) by (rewrite embNatQ, <- Q1, <- archimedean.Qplus; reflexivity).
  rewrite two in Hq |- *. rewrite <- Ah in Hq.
  pose proof (taylor_value_increment d g (cvec (S d) x) i (qpow 2 0) Hi h N Hq) as T.
  change (taylor_value (taylor_list (poly_lie_deriv g) (poly_comp1 i) N) (cvec (S d) x) h) with (eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv g) (poly_comp1 i) N) (cvec (S d) x)) h) in T.
  rewrite cvec_nth in T by auto. fold r in T. rewrite Ah in T.
  change (qpow 2 0) with 1%Q in T. rewrite Q1, mul1 in T. exact T.
Qed.
End TaylorR.

(* the same on Q, by mapping the polynomials to RQ *)
Section TaylorQ.
Variable d : nat.
Variable f : @tuple (S d) (@mpoly Q (S d)).

Definition rq (x : Q) : Q := 4 * poly_M 1 f (cvec (S d) x) * 1.

Let Rq (q : Q) (a : RQ) := SetoidClass.equiv a (inject_Q q).
Let Rq0 : Rq 0 zero. Proof. unfold Rq. rewrite Q0. reflexivity. Qed.
Let Rq1 : Rq 1 one. Proof. unfold Rq. rewrite Q1. reflexivity. Qed.
Let Rq_add a b a' b' : Rq a b -> Rq a' b' -> Rq (a + a') (add b b').
Proof. unfold Rq. intros -> ->. rewrite archimedean.Qplus. reflexivity. Qed.
Let Rq_mul a b a' b' : Rq a b -> Rq a' b' -> Rq (a * a') (mul b b').
Proof. unfold Rq. intros -> ->. rewrite archimedean.Qmult. reflexivity. Qed.
Let Rq_abs a b : Rq a b -> Rq (Qabs a) (abs b).
Proof. unfold Rq. intros ->. apply abs_inject_Q. Qed.
Let Rq_max a b a' b' : Rq a b -> Rq a' b' -> Rq (Qmax a a') (max b b').
Proof.
  unfold Rq. intros -> ->. apply req_iff. destruct (Q.max_spec_le a a') as [[L ->]|[L ->]].
  - apply CRmax_right. apply archimedean.Qle. exact L.
  - apply CRmax_left. apply archimedean.Qle. exact L.
Qed.

Let fR : @tuple (S d) (@mpoly RQ (S d)) := tuple_map (mpoly_map inject_Q) f.

Let f_rel : trel (mrel Rq (S d)) f fR.
Proof.
  intros i Hi a b. unfold fR. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
  rewrite (tuple_nth_indep f i a zero) by auto. generalize (tuple_nth i f zero). generalize (S d) as n.
  intros n. induction n; intros p; [unfold Rq; simpl; reflexivity|].
  induction p; simpl; constructor; auto.
Qed.

Lemma taylor_Q_near N i x h : (i < S d)%nat -> 0 <= h -> 2 * (h * rq x) <= 1 ->
  Qabs (eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv f) (poly_comp1 i) N) (cvec (S d) x)) h - x) <= 2 * (h * rq x).
Proof.
  intros Hi h0 Hq.
  assert (Y : trel Rq (cvec (S d) x) (cvec (S d) (inject_Q x : RQ))) by (apply cvec_trel; unfold Rq; reflexivity).
  assert (Ev : Rq (eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv f) (poly_comp1 i) N) (cvec (S d) x)) h)
                  (eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv fR) (poly_comp1 i) N) (cvec (S d) (inject_Q x))) (inject_Q h))).
  { apply (eval_poly_rel Rq); auto; [|unfold Rq; reflexivity].
    apply (taylor_coeffs_rel Rq); auto; [intros; unfold Rq; reflexivity|]. apply (lie_taylor_list_rel Rq); auto. }
  assert (Er : Rq (rq x) (Rb d fR (cvec (S d) (inject_Q x)) (qpow 2 0))).
  { unfold rq, Rb. change (qpow 2 0) with 1%Q. unfold Rq. rewrite Mw_poly_M by (unfold QPos; reflexivity). fold (Rq 1 (inject_Q 1)).
    apply Rq_mul; [apply Rq_mul|unfold Rq; reflexivity]; [unfold Rq; reflexivity|].
    apply (poly_M_with_rel Rq Rq abs abs); auto. }
  assert (two : Rq 2 (embNat 2)) by (unfold Rq; reflexivity).
  apply (Qle_of (R := ConstructiveRcomplete.CRealConstructive)). rewrite <- abs_inject_Q, inject_Q_minus, archimedean.Qmult, archimedean.Qmult.
  unfold Rq in Ev, Er, two. rewrite <- Ev, <- Er, <- two.
  apply taylor_near; auto.
  - rewrite <- Q0. apply archimedean.Qle. exact h0.
  - rewrite Er, two, <- archimedean.Qmult, <- archimedean.Qmult, <- Q1. apply archimedean.Qle. exact Hq.
Qed.
End TaylorQ.

Lemma Rs_max rho a b a' b' : 0 <= rho -> Rs rho a b -> Rs rho a' b' -> Rs rho (maj_max a a') (maj_max b b').
Proof.
  unfold Rs. simpl. intros r0 [? [? [? [? [? [? ?]]]]]] [? [? [? [? [? [? ?]]]]]].
  pose proof (Q.le_max_l (mc a) (mc a')). pose proof (Q.le_max_l (mr a) (mr a')). pose proof (Q.le_max_l (mu a) (mu a')).
  pose proof (Q.le_max_l (mr b) (mr b')).
  pose proof (Q.le_max_l (mc b) (mc b')). pose proof (Q.le_max_r (mc b) (mc b')).
  pose proof (Q.le_max_l (mu b) (mu b')). pose proof (Q.le_max_r (mu b) (mu b')).
  assert (rho * mr b <= rho * Qmax (mr b) (mr b')) by nra.
  assert (rho * mr b' <= rho * Qmax (mr b) (mr b')) by (pose proof (Q.le_max_r (mr b) (mr b')); nra).
  repeat split; try lra; apply Q.max_lub; lra.
Qed.

(* the coefficients of the right-hand side and of the derivative polynomials, on balls
   and on Q, are bounded by those of the right-hand side with absolute values (fabs) *)
Lemma mrel_map_self {X Z} (S : X -> Z -> Prop) (g : X -> Z) n p :
  (forall a, S a (g a)) -> mrel S n p (mpoly_map g p).
Proof. intros G. revert p. induction n; simpl; auto. intros p. induction p; constructor; auto. Qed.

(* the norms of coefficients: c_norm c is a rational bound for the norm of c, the norm is
   subadditive and submultiplicative, and the balls of coefficients are rounded to them *)
Class CoeffNorm (C : Type) := c_norm : C -> Q.

Class CoeffNormSound (C : Type) `{RawRingWithOpp (A := C)} (Bt : Type) `{BoundedRounding Bt} `{CoeffBall C Bt} `{CoeffNorm C} := {
  c_norm_nonneg c : 0 <= c_norm c;
  c_norm0 : c_norm (zero : C) <= 0;
  c_norm1 : c_norm (one : C) <= 1;
  c_norm_add (a b : C) : c_norm (add a b) <= c_norm a + c_norm b;
  c_norm_mul (a b : C) : c_norm (mul a b) <= c_norm a * c_norm b;
  c_ball_rounded w : (0 <= w)%Z -> forall c n, rounded bt_loss w (c_ball w c n) (c_norm c * (1 # n)) 0 }.

#[global] Instance real_coeff_norm : CoeffNorm Qr := fun c => Qabs (qr c).

#[global] Instance real_coeff_norm_sound : CoeffNormSound Qr ball.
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
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} {Bt : Type} `{BB : BoundedRounding Bt}
  `{CB : !CoeffBall C Bt} `{CN : !CoeffNorm C} `{CNS : !CoeffNormSound C Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} (rhs : @tuple (S d) (PolyExpr C)).
Variable K : Q.
Hypotheses (K4 : 4 <= K) (HK : Qabs bt_loss <= K).
#[local] Instance maj_ring4 : @RawRing maj _ := maj_rawRing K.
#[local] Instance maj_opp4 : @RawRingWithOpp maj _ _ := maj_rawRingWithOpp K.
#[local] Instance maj_ops4 : @RawFieldOps maj _ _ _ := maj_rawFieldOps K.

(* the right-hand side with the norms of its coefficients *)
Definition fabs : @tuple (S d) (@mpoly Q (S d)) := tuple_map (mpoly_map c_norm) (vecp (fun c : C => c) (S d) rhs).

Definition RA (c : C) (a : Q) := c_norm c <= a.

Lemma RA_ops : RA zero zero /\ RA one one /\
  (forall a b a' b', RA a b -> RA a' b' -> RA (add a a') (add b b')) /\
  (forall a b a' b', RA a b -> RA a' b' -> RA (mul a a') (mul b b')).
Proof.
  unfold RA. split; [|split; [|split]].
  - apply c_norm0.
  - apply c_norm1.
  - intros a b a' b' Ha Ha'. eapply Qle_trans; [apply c_norm_add|]. cbn [add Q_rawRing]. lra.
  - intros a b a' b' Ha Ha'. eapply Qle_trans; [apply c_norm_mul|]. cbn [mul Q_rawRing].
    apply Qmult_le_compat_nonneg; split; auto; apply c_norm_nonneg.
Qed.

Lemma rhs_RA : trel (mrel RA (S d)) (vecp (fun c : C => c) (S d) rhs) fabs.
Proof.
  intros i Hi a b. unfold fabs. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly C (S d))) by auto.
  rewrite (tuple_nth_indep _ i a zero) by (unfold vecp; rewrite ?tuple_map_length; auto).
  apply mrel_map_self. intros c. unfold RA. apply Qle_refl.
Qed.

(* the derivative polynomials of the component i divided by k!, with the norms of the coefficients *)
Definition fabs_list i N : list (@mpoly Q (S d)) :=
  scale_list (fun k a => inv_fact k * a) (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N).

Lemma inv_fact_pos k : Qeq (inv_fact k) (1 # fact_pos k).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [inv_fact fact_pos]. rewrite IH. reflexivity. Qed.

Lemma fabs_list_at i N x h :
  Qeq (eval_poly (taylor_coeffs_with (fun _ c => c) (fabs_list i N) (cvec (S d) x)) h)
      (eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) (cvec (S d) x)) h).
Proof.
  refine (taylor_value_scale_list (A := Q) (fun k (a : Q) => inv_fact k * a) _ _ _ _ mul _ _ _ _).
  - intros k a b E. change (Qeq (inv_fact k * a) (inv_fact k * b)). rewrite (E : Qeq a b). reflexivity.
  - intros k. change (Qeq (inv_fact k * 0) 0). ring.
  - intros k a b. change (Qeq (inv_fact k * (a + b)) (inv_fact k * a + inv_fact k * b)). ring.
  - intros k a b. change (Qeq (inv_fact k * (a * b)) (a * (inv_fact k * b))). ring.
  - intros a b E. change (Qeq (h * a) (h * b)). rewrite (E : Qeq a b). reflexivity.
Qed.

Definition Rb w (a : Q) (b : Bt) := 0 <= a /\ bounded w b (cst K a).

Lemma RA_Rb w (w0 : (0 <= w)%Z) n q a : RA q a -> Rb w ((1 # n) * a) (c_ball w q n).
Proof.
  unfold RA, Rb. intros Hq. pose proof (c_norm_nonneg q). pose proof (loss_le K HK) as [L K0].
  assert (n0 : 0 <= 1 # n) by discriminate.
  assert (H1 : c_norm q * (1 # n) <= (1 # n) * a) by (rewrite Qmult_comm; apply Qmult_le_l'; auto).
  assert (H2 : 0 <= c_norm q * (1 # n)) by (apply Qmult_le_0_compat; auto).
  split; [lra|]. set (b := (1 # n) * a) in *. set (c := c_norm q * (1 # n)) in *.
  assert (K * (1 + c + 0 + 2 * 0) <= K * (1 + b + 0 + 2 * 0)) by (apply Qmult_le_l'; lra).
  apply (bounded_weaken w _ (cst K c)); cbn [mc mr mu cst maj_round]; try lra.
  apply (bounded_round K HK w _ _ _ _ _ (c_ball_rounded w w0 q n)); cbn [mc mr mu]; fold c; auto; lra.
Qed.

Lemma Rb_proper w a a' b : Qeq a a' -> Rb w a b -> Rb w a' b.
Proof.
  intros E [A0 Hb]. split; [lra|]. pose proof (loss_le K HK) as [L K0].
  assert (K * (1 + a + 0 + 2 * 0) <= K * (1 + a' + 0 + 2 * 0)) by (apply Qmult_le_l'; lra).
  apply (bounded_weaken w _ _ _ Hb); cbn [mc mr mu cst maj_round]; lra.
Qed.

Lemma rhs_bounded w (w0 : (0 <= w)%Z) : trel (mrel (Rb w) (S d)) fabs (ball_rhs w d rhs).
Proof.
  intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly C (S d))) by auto.
  apply (mrel_map RA); [|apply rhs_RA; auto].
  intros q x Hq. apply (Rb_proper w ((1 # 1) * x)); [ring|apply RA_Rb; auto].
Qed.

Lemma Fis_bounded {Nmax} (F : @tuple (S d) (list (@mpoly C (S d)))) w (w0 : (0 <= w)%Z) N i :
  F = taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax -> (N <= Nmax)%nat -> (i < S d)%nat ->
  let l := tuple_nth i (ball_Fis w d F) nil in
  Forall2 (mrel (Rb w) (S d)) (fabs_list i N) (skipn (length l - S N) l).
Proof.
  intros -> HN Hi l. unfold l, ball_Fis, taylor_lists.
  rewrite (tuple_map_nth _ _ _ _ (nil : list (@mpoly C (S d)))) by auto.
  destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ zero), T by auto.
  rewrite scale_list_length, taylor_list_length. replace (S Nmax - S N)%nat with (Nmax - N)%nat by lia. unfold fabs_list.
  rewrite <- (taylor_list_skipn (poly_lie_deriv fabs) (poly_comp1 i) Nmax N HN), <- scale_list_skipn.
  apply Forall2_skipn, (scale_list_rel (fun a c => RA c a)).
  { intros k a c Hc. cbv zeta. apply (Rb_proper w ((1 # fact_pos k) * a)); [rewrite inv_fact_pos; reflexivity|apply RA_Rb; auto]. }
  apply Forall2_mrel_flip. destruct RA_ops as [R0 [R1 [Ra Rm]]].
  apply (lie_taylor_list_rel RA R0 R1 Ra Rm d _ _ Nmax i rhs_RA).
Qed.

(* the bound for the weight exponent (ballstep.v) of balls with centers <= M, radii <= 1 *)
Definition kmax (M : Q) : nat := Z.to_nat (Z.log2_up (Qceiling (M + 1 + 2 * K * (2 + M)))).

(* the bound for the step bound radius (ballstep.v) of balls with centers <= M, radii <= 1 *)
Definition radius_max (M : Q) : Q :=
  let P := poly_M (Maj (qpow 2 (kmax M)) 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M 1 0)) in
  4 * (mc P + mr P + 2 * mu P).

Section RadiusBound.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
#[local] Instance rb_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance rb_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance rb_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Instance rb_bt_ring : @RawRing Bt _ := bt_rawRing w.

Lemma weight_le (y : @tuple (S d) Bt) M rho : 0 <= M -> rho <= 1 ->
  (forall i, (i < S d)%nat -> bounded w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  (weight_exp w y <= kmax M)%nat.
Proof.
  intros M0 r1 Hy. unfold weight_exp, kmax.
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
    pose proof (sup_bounded w _ _ (bE_norm K HK w w0 _ _ (Hy i (Hl i (or_introl eq_refl))))) as Hs.
    cbn [mc mr mu maj_round] in Hs. unfold sup in Hs.
    pose proof (Qmake_mul_p (Z.abs (m (bt_norm w (tuple_nth i y (bt_zero w)))) + e (bt_norm w (tuple_nth i y (bt_zero w)))) _ (shiftl_pos w w0)) as Es.
    set (sz := _ # _) in Hs, Es.
    set (P := inject_Z (Z.shiftl 1 w)) in *.
    assert (EP : Qeq (inject_Z (2 ^ (w + L))) (P * inject_Z (2 ^ L))) by (unfold P; rewrite Z.shiftl_1_l, Z.pow_add_r, inject_Z_mult by lia; reflexivity).
    rewrite Zle_Qle, <- Es, EP.
    assert (K * (1 + M + rho + 2 * 0) <= K * (2 + M)) by (apply Qmult_le_l'; lra).
    assert (Sz : sz <= inject_Z (2 ^ L)) by (unfold X in CL; lra).
    apply (Qle_trans _ (inject_Z (2 ^ L) * P)); [apply Qmult_le_compat_r; lra|]. rewrite Qmult_comm. apply Qle_refl. }
  assert (Lg : (Z.log2 FX <= w + L)%Z).
  { rewrite <- (Z.log2_pow2 (w + L)) by lia. apply Z.log2_le_mono. exact F. }
  lia.
Qed.

Lemma bounded_bpow2 k : bounded w (bpow2 w k) (Maj (qpow 2 k) 0 0).
Proof.
  assert (N0 : (0 <= 2 ^ Z.of_nat k)%Z) by (apply Z.pow_nonneg; lia).
  assert (W : (0 <= 2 ^ w)%Z) by (apply Z.pow_nonneg; lia).
  assert (Q0 : 0 <= inject_Z (2 ^ Z.of_nat k)) by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
  unfold bounded. cbn [bt_center bt_radius real_ball_size bpow2 m e mc mr mu]. rewrite qpow2, !(size_ulp w).
  change (inject_Z 0) with 0. repeat split; try lra.
  replace (Z.abs (Z.shiftl 1 (w + Z.of_nat k))) with (Z.shiftl 1 w * 2 ^ Z.of_nat k)%Z
    by (rewrite !Z.shiftl_1_l, Z.pow_add_r by lia; lia).
  rewrite inject_Z_mult.
  assert (E : Qeq (inject_Z (Z.shiftl 1 w) * inject_Z (2 ^ Z.of_nat k) * ulp w) (inject_Z (2 ^ Z.of_nat k) * (ulp w * inject_Z (Z.shiftl 1 w)))) by ring.
  rewrite E, ulp_p by auto. lra.
Qed.

Lemma radius_bounded (y : @tuple (S d) Bt) M rho : 0 <= M -> 0 <= rho -> rho <= 1 ->
  (forall i, (i < S d)%nat -> bounded w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  0 <= radius w (weight_exp w y) (ball_rhs w d rhs) y <= radius_max M.
Proof.
  intros M0 r0 r1 Hy. assert (K0 : 0 <= K) by lra. pose proof (real_loss K K4) as KR.
  set (k := weight_exp w y). assert (Kk : (k <= kmax M)%nat) by (apply (weight_le y M rho); auto).
  set (G := qpow 2 (kmax M)).
  assert (G0 : 0 <= G) by (unfold G; rewrite qpow2; change 0 with (inject_Z 0); rewrite <- Zle_Qle; apply Z.pow_nonneg; lia).
  assert (Bk : bounded w (bpow2 w k) (Maj G 0 0)).
  { apply (bounded_weaken _ _ _ _ (bounded_bpow2 k)); cbn [mc mr mu]; try lra.
    unfold G. rewrite !qpow2, <- Zle_Qle. apply Z.pow_le_mono_r; lia. }
  assert (Hp : trel (mrel (bounded w) (S d)) (ball_rhs w d rhs) (tuple_map (mpoly_map (cst K)) fabs)).
  { intros i Hi a b. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
    apply (mrel_map (Rb w)); [intros ? ? [_ Hb]; exact Hb|]. apply (rhs_bounded w w0 i Hi zero a). }
  assert (B : bounded w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y) (poly_M (Maj G 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M rho 0)))).
  { apply (poly_M_with_rel (bounded w) (bounded w)); auto.
    - apply bE_zero; auto.
    - apply bE_one; auto.
    - intros; apply bE_add; auto.
    - intros; apply bE_mul; auto.
    - intros; apply bE_norm; auto.
    - exact (bE_zero (Bt := ball) w w0).
    - intros a b a' b' Ha Ha'. exact (bE_add (Bt := ball) K KR w w0 _ _ _ _ Ha Ha').
    - intros a b a' b' Ha Ha'. exact (bE_mul (Bt := ball) K KR w w0 _ _ _ _ Ha Ha').
    - intros; apply bounded_max; auto.
    - intros i Hi a b. rewrite (tuple_nth_indep y i a (bt_zero w)), cvec_nth by auto. apply Hy; auto. }
  destruct (Rs_ops K K0 1 ltac:(lra) ltac:(lra)) as [S0 [S1 [Sa [Sm _]]]].
  assert (Sc : Rs 1 (poly_M (Maj G 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M rho 0)))
                    (poly_M (Maj G 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M 1 0)))).
  { apply (poly_M_with_rel (Rs 1) (Rs 1) abs abs); auto.
    - intros a b Ha. apply (Rs_round K K0 1 ltac:(lra) a b Ha).
    - intros a b a' b' Ha Ha'; exact (Rs_max 1 a b a' b' ltac:(lra) Ha Ha').
    - unfold Rs; cbn [mc mr mu]; repeat split; lra.
    - intros i Hi a b. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
      rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
      apply (mrel_map_2 (fun a b => Rb w a b) _ _ _ _ _ (tuple_nth i (ball_rhs w d rhs) zero)); [|apply rhs_bounded; auto].
      intros a' b' [A _]. apply Rs_cst; auto; lra.
    - apply cvec_trel. unfold Rs; simpl; repeat split; lra. }
  unfold radius, radius_max. cbv zeta.
  fold G. set (P := poly_M (Maj G 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M 1 0))) in *.
  pose proof (sup_bounded w _ _ B) as U. destruct Sc as [? [? [? [? [? [? ?]]]]]].
  assert (Sp : 0 <= sup w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y)).
  { destruct B as [_ [Be _]]. apply (size_nonneg_inv w) in Be. apply size_nonneg. lia. }
  set (X := poly_M (Maj G 0 0) (tuple_map (mpoly_map (cst K)) fabs) (cvec (S d) (Maj M rho 0))) in *.
  set (sp := sup w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y)) in *.
  assert (sp <= mc P + mr P + 2 * mu P) by lra.
  assert (tk : 0 <= Qmake 1 (two_pow k) <= 1) by (unfold QArith_base.Qle; simpl; lia).
  set (tw := Qmake 1 (two_pow k)) in *.
  assert (0 <= sp * tw <= sp) by nra.
  assert (Qeq (4 * sp * tw) (4 * (sp * tw))) by ring. split; nra.
Qed.

(* a successful step at a ball with centers <= M and radii <= rho: the new radii *)
Lemma step_bound {Nmax} (F : @tuple (S d) (list (@mpoly C (S d)))) N (y y' : @tuple (S d) Bt) M rho s :
  F = taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax -> (1 <= N <= Nmax)%nat ->
  0 <= M -> 0 <= rho -> rho <= 1 ->
  (forall i, (i < S d)%nat -> bounded w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  2 * ((1 # Z.to_pos (Z.shiftl 1 s)) * rq d fabs M) <= 1 -> 2 * ((1 # Z.to_pos (Z.shiftl 1 s)) * rq d fabs (M + 1)) <= 1 ->
  trunc N (weight_exp w y) (radius w (weight_exp w y) (ball_rhs w d rhs) y) s <= 1 ->
  step w (ball_rhs w d rhs) (ball_Fis w d F) N s y = Some y' ->
  forall i, (i < S d)%nat -> bt_radius w (tuple_nth i y' (bt_zero w)) <=
    rho * (1 + 2 * (1 # Z.to_pos (Z.shiftl 1 s)) * (rq d fabs (M + 1) + rq d fabs M))
      + trunc N (weight_exp w y) (radius w (weight_exp w y) (ball_rhs w d rhs) y) s
      + (taylor_round K d (fabs_list i N) M + 2) * ulp w.
Proof.
  intros HF HN M0 r0 r1 Hy HrM HrM1 Ht1 Es.
  pose proof (radius_bounded y M rho M0 r0 r1 Hy) as [R0 _].
  unfold trunc in Ht1 |- *. set (h := 1 # Z.to_pos (Z.shiftl 1 s)) in *.
  change (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) with h in Ht1 |- *.
  set (q := radius w (weight_exp w y) (ball_rhs w d rhs) y * h) in *.
  set (k := weight_exp w y) in *.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  assert (q0 : 0 <= q) by (unfold q; apply Qmult_le_0_compat; auto).
  unfold step, step_at in Es. cbv zeta in Es. fold k h q in Es.
  destruct (Qle_bool q (1 # 4) && Z.leb 0 s && Z.leb s w)%bool eqn:Cq; [|discriminate].
  rewrite !andb_true_iff, !Z.leb_le in Cq. destruct Cq as [[_ C0] Cw].
  revert Es. destruct (seq_to_tuple _ _) as [t T]. cbn [proj1_sig]. intros Es. injection Es as <-.
  intros i Hi. rewrite T by auto.
  (* the truncation error in units: tq <= u 2^-w <= tq + 2^-w *)
  set (tq := qpow 2 k * (2 * qpow q (S N))) in *.
  assert (tq0 : 0 <= tq) by (apply Qmult_le_0_compat; [apply qpow_nonneg; discriminate|apply Qmult_le_0_compat; [discriminate|apply qpow_nonneg, q0]]).
  pose proof (ulp_bounds w) as [u0 u1]. pose proof (ulp_p w w0) as Up. pose proof (p_ge1 w w0) as P1.
  pose proof (Qceiling_lt (tq * inject_Z (Z.shiftl 1 w))) as U. pose proof (Qle_ceiling (tq * inject_Z (Z.shiftl 1 w))) as U'.
  change (Qceiling (tq * inject_Z (Z.shiftl 1 w))) with (ulps w tq) in U, U'.
  set (t' := ulps w tq) in *. set (P := inject_Z (Z.shiftl 1 w)) in *.
  assert (t'0 : (0 <= t')%Z) by (rewrite Zle_Qle; apply (Qle_trans _ (tq * P)); [apply Qmult_le_0_compat; lra|exact U']).
  assert (Tu : inject_Z t' * ulp w <= tq + ulp w).
  { unfold Zminus in U. rewrite inject_Z_plus in U. change (inject_Z (- (1))) with (-1) in U.
    assert (inject_Z t' * ulp w <= (tq * P + 1) * ulp w) by (apply Qmult_le_compat_r; lra).
    assert (Qeq ((tq * P + 1) * ulp w) (tq + ulp w)) by (transitivity (tq * (ulp w * P) + ulp w); [ring|rewrite Up; ring]). lra. }
  assert (Tv : inject_Z (t' + 1) * ulp w <= tq + 2 * ulp w) by (rewrite inject_Z_plus, Qmult_plus_distr_l; change (inject_Z 1) with 1; lra).
  (* the radius of the Taylor polynomial on balls, and its values on Q at M and M + 1 *)
  pose proof (taylor_radius K K4 HK w w0 d _ _ (Fis_bounded F w w0 N i HF ltac:(lia) Hi) y M rho s M0 r0 r1 ltac:(lia) ltac:(lia) Hy (t' + 1)%Z ltac:(lia) ltac:(lra)) as TR.
  unfold taylor_ball in TR.
  pose proof (taylor_Q_near d fabs N i M h Hi h0 HrM) as QM.
  pose proof (taylor_Q_near d fabs N i (M + 1) h Hi h0 HrM1) as QM1.
  unfold taylor_at in TR. fold h in TR. rewrite !fabs_list_at in TR. apply Qabs_Qle_condition in QM, QM1.
  set (a := eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) (cvec (S d) M)) h) in *.
  set (b := eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) (cvec (S d) (M + 1))) h) in *.
    set (rr := 2 * h * (rq d fabs (M + 1) + rq d fabs M)) in *.
  assert (Hd : rho * (b - a) <= rho * (1 + rr)) by (apply Qmult_le_l'; unfold rr; lra).
  apply (Qle_trans _ _ _ TR). rewrite Qmult_plus_distr_l. lra.
Qed.
End RadiusBound.
End Coefficients.

(* the centers of the balls of a run are bounded through the solution of the IVP *)
Lemma time_nonneg ss : 0 <= time ss.
Proof.
  unfold time. rewrite Qred_correct.
  assert (G : forall l q, 0 <= q -> 0 <= fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s))) l q).
  { induction l as [|x l IH]; intros q Q0; simpl; auto. apply IH.
    assert (0 <= 1 # Z.to_pos (Z.shiftl 1 x)) by (unfold QArith_base.Qle; simpl; lia). lra. }
  apply G. lra.
Qed.

(* the sizes of balls and the norm: the norm of the center of a ball around x is at most
   |x| plus the radius; the start balls have radius <= K (1 + |x|) 2^-w *)
Section SizeSound.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)} `{BZ : !BallSize Bt} `{BB : !BoundedRounding Bt} `{BA : !BallApprox E Bt}.

Class SizeSound := {
  inbE_size w x b : (0 <= w)%Z -> inbE w x b -> 0 <= bt_radius w b /\
    CRle CR (inject_Q (bt_center w b)) (add (norm x) (inject_Q (bt_radius w b)));
  approx_radius w x q : (0 <= w)%Z -> CRle CR (norm x) (inject_Q q) -> bt_radius w (bt_of w x) <= bt_loss * (1 + q) * ulp w }.
End SizeSound.

Section RealSize.
Add Ring BRRing: (ComRingTheory (A := BR)).
#[global] Instance real_size_sound : SizeSound (CR := BRealConstructive) (E := BR) (Bt := ball).
Proof.
  constructor.
  - intros w x b w0 [He Hz]. split; [apply size_nonneg, He|]. unfold near in Hz. cbn [bt_center bt_radius real_ball_size].
    set (c := m b # _) in *. set (r := e b # _) in *.
    fold r.
    change (Z.abs (m b) # Z.to_pos (Z.shiftl 1 w)) with (Qabs c).
    rewrite <- abs_inject_Q. change (norm x) with (abs x).
    assert (Ex : (inject_Q c : BR) == add x (opp (minus x (inject_Q c)))) by ring.
    rewrite Ex. apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp.
    apply le_le_plus_le; [apply le_refl|exact Hz].
  - intros w x q w0 Hq. cbn [bt_radius real_ball_size bt_loss real_rounding]. rewrite size_ulp.
    assert (q0 : 0 <= q) by (apply (Qle_of (R := BRealConstructive)); rewrite Q0; exact (le_trans _ _ _ (norm_nonneg x) Hq)).
    apply Qmult_le_compat_r; [|discriminate]. apply (Qle_trans _ (inject_Z 4)); [rewrite <- Zle_Qle; apply bs_e|change (inject_Z 4) with 4; lra].
Qed.
End RealSize.

(* if the solution Y is bounded by B on [0, T], then the centers of the balls after
   steps of total time <= T are bounded by B plus their radius (radii are >= 0) *)
Section Center.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)} `{BZ : !BallSize Bt} `{BB : !BoundedRounding Bt} `{BA : !BallApprox E Bt}
  `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{SS : !SizeSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

Lemma end_center (Y : CRcarrier CR -> @tuple (S d) E) (T B : Q) w N pre yb : (0 <= w)%Z -> (N <= Nmax)%nat ->
  ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  (forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat -> CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B)) ->
  time pre <= T -> brun D w N pre = Some yb ->
  forall i, (i < S d)%nat -> 0 <= bt_radius w (tuple_nth i yb (bt_zero w)) /\
  bt_center w (tuple_nth i yb (bt_zero w)) <= B + bt_radius w (tuple_nth i yb (bt_zero w)).
Proof.
  intros w0 LN [Y0 DY] HB HT E' i Hi. rewrite (brun_run _ _ _ _ LN) in E'.
  (* the solution at time pre lies in the ball *)
  assert (Yb : inbE w (tuple_nth i (Y (inject_Q (time pre))) zero) (tuple_nth i yb (bt_zero w))).
  { destruct pre as [|s pre'].
    - cbn [run] in E'. injection E' as <-. change (time nil) with 0%Q.
      refine (inbE_proper w _ _ _ _ (y0_inb D w w0 i Hi zero (bt_zero w))).
      apply tuple_nth_proper; [symmetry; exact Y0|reflexivity].
    - assert (Hr : run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) (const_order N (s :: pre')) (ball_y0 D w) <> None)
        by (rewrite E'; discriminate).
      destruct (ball_run_correct (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) Nmax w w0 _ _ (encl_D D w w0)
                  _ (const_order_ok _ _ (s :: pre') LN) (start D) (ball_y0 D w) (y0_inb D w w0) Hr ltac:(simpl; lia)) as [Y' [[[[_ _] Sb] _] U]].
      rewrite const_order_snd in *.
      pose proof (Sb (length (s :: pre')) w _ _ (const_order N (s :: pre')) (ball_y0 D w) yb w0 (encl_D D w w0)
                    ltac:(unfold const_order; rewrite length_map; apply le_n) (const_order_ok _ _ _ LN)
                    ltac:(rewrite firstn_all; apply const_order_snd) (y0_inb D w w0) E' i Hi zero (bt_zero w)) as X.
      rewrite firstn_all in X.
      assert (L : CRle CR (inject_Q (time (s :: pre'))) (inject_Q T)) by (apply Qle; exact HT).
      assert (I : in_interval (inject_Q 0) (inject_Q (time (s :: pre'))) (inject_Q (time (s :: pre')) : CRcarrier CR))
        by (split; [apply Qle, time_nonneg|apply le_refl]).
      pose proof (U Y (pair Y0 (solution_restrict _ _ _ _ _ _ (le_refl _) L DY)) _ I) as UY.
      refine (inbE_proper w _ _ _ _ X). apply tuple_nth_proper; [symmetry; exact UY|reflexivity]. }
  assert (I : in_interval (inject_Q 0) (inject_Q T) (inject_Q (time pre) : CRcarrier CR)) by (split; apply Qle; [apply time_nonneg|exact HT]).
  specialize (HB _ I i ltac:(lia)).
  destruct (inbE_size w _ _ w0 Yb) as [He Hc]. split; [exact He|].
  apply (Qle_of (R := CR)). rewrite Qplus.
  exact (le_trans _ _ _ Hc (le_le_plus_le _ _ _ _ HB (le_refl _))).
Qed.
End Center.

Lemma shiftl_add a b : (0 <= a)%Z -> (0 <= b)%Z ->
  Qeq (inject_Z (Z.shiftl 1 (a + b))) (inject_Z (Z.shiftl 1 a) * inject_Z (Z.shiftl 1 b)).
Proof. intros A B. rewrite !Z.shiftl_1_l, Z.pow_add_r, inject_Z_mult by lia. reflexivity. Qed.

(* L = log2_up (ceil (4 r)) satisfies 4 r <= 2^L *)
Lemma step_exp r : let L := Z.log2_up (Qceiling (4 * r)) in (0 <= L)%Z /\ 4 * r <= inject_Z (Z.shiftl 1 L).
Proof.
  intros L. split; [apply Z.log2_up_nonneg|]. apply (Qle_trans _ _ _ (Qle_ceiling _)).
  rewrite Z.shiftl_1_l, <- Zle_Qle. destruct (Z.le_gt_cases (Qceiling (4 * r)) 0) as [X|X].
  - pose proof (Z.pow_nonneg 2 L ltac:(lia)). lia.
  - apply Z.log2_log2_up_spec, X.
Qed.

Lemma time_snoc pre s : Qeq (time (pre ++ cons s nil)) (time pre + (1 # Z.to_pos (Z.shiftl 1 s))).
Proof. unfold time. rewrite !Qred_correct, fold_left_app. reflexivity. Qed.

Lemma rq_nonneg {d} f x : 0 <= rq d f x.
Proof.
  unfold rq, poly_M, poly_M_with. simpl max.
  match goal with |- context [Qmax 1 ?t] => pose proof (Q.le_max_l 1 t); set (u := Qmax 1 t) in * end.
  apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; [discriminate|apply (Qle_trans _ 1); [discriminate|assumption]|discriminate].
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

(* M >= rho = 2^k, so the rate 4 M / rho of a step is at least 4 *)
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
  (0 <= s)%Z /\ (g <= s * Z.of_nat N)%Z /\ trunc N k r s * e2 (s + g) <= 2 * (qpow 2 k * r).
Proof.
  intros g0 j0 Gu r1 Hs. unfold step_size in Hs. destruct (step_exp r) as [_ L1].
  assert (L2 : (2 <= Z.log2_up (Qceiling (4 * r)))%Z).
  { change 2%Z with (Z.log2_up 4). apply Z.log2_up_le_mono. rewrite Zle_Qle.
    apply (Qle_trans _ (4 * r)); [change (inject_Z 4) with 4; lra|apply Qle_ceiling]. }
  set (l := Z.log2_up (Qceiling (4 * r))) in *.
  (* r h <= 2^-u with g <= u N *)
  set (u := (j + 2)%Z) in *. assert (s0 : (0 <= s)%Z) by lia. assert (u0 : (0 <= u)%Z) by lia.
  split; [exact s0|]. split; [assert (u <= s)%Z by lia; nia|].
  unfold trunc. set (h := Qmake 1 (Z.to_pos (Z.shiftl 1 s))). pose proof (h_e2 s s0) as hs. fold h in hs.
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

Section Reach.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)} `{BZ : !BallSize Bt} `{BB : !BoundedRounding Bt} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{SS : !SizeSound (CR := CR) (E := Ev) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound Cf Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).
Hypothesis HN : (1 <= Nmax)%nat.
Variables (Y : CRcarrier CR -> @tuple (S d) Ev) (T B : Q).
Hypothesis HY : ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y.
Hypothesis HB : forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
  CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).

(* L bounds the loss of the operations; bound for the centers, for the step radius r, the growth rate a of the radii, the
   rounding error c per step, the error K per time, the number n of factors, and the
   exponent bounds of the step sizes *)
Let L := 4 + Qabs (bt_loss (Bt := Bt)).
Let M := Qabs B + 1.
Let I0 := L * (1 + Qabs B).
Let Rm := radius_max (ivp_rhs ivp) L M.
Let a := 2 * (rq d (fabs (ivp_rhs ivp)) (M + 1) + rq d (fabs (ivp_rhs ivp)) M).
Let round N := fold_right Qmax 0 (map (fun i => taylor_round L d (fabs_list (ivp_rhs ivp) i N) M) (seq 0 (S d))).
Let c := fold_right Qmax 0 (map round (seq 0 (S Nmax))) + 2.
Let G := qpow 2 (kmax L M).
Let K := 2 * (G * Rm) + c.
Let n := S (Z.to_nat (Qceiling (2 * a * (Qabs T + 1)))).
Let Lx := Z.log2_up (Qceiling (4 * Rm)).

Lemma L4 : 4 <= L.
Proof. unfold L. pose proof (Qabs_nonneg (bt_loss (Bt := Bt))). lra. Qed.

Lemma HL : Qabs (bt_loss (Bt := Bt)) <= L.
Proof. unfold L. lra. Qed.

Lemma I0_nonneg : 0 <= I0.
Proof. apply Qmult_le_0_compat; [pose proof L4|pose proof (Qabs_nonneg B)]; lra. Qed.

Lemma Rm_nonneg : 0 <= Rm.
Proof.
  assert (M0 : 0 <= M) by (unfold M; pose proof (Qabs_nonneg B); lra).
  assert (Hz : forall i, (i < S d)%nat -> bounded 0 (tuple_nth i (cvec (S d) (bt_zero 0)) (bt_zero 0)) (Maj M 0 0)).
  { intros i Hi. rewrite cvec_nth by auto. apply (bounded_weaken _ _ _ _ (bE_zero 0 (Z.le_refl 0))); simpl; lra. }
  destruct (radius_bounded (ivp_rhs ivp) L L4 HL 0 (Z.le_refl 0) (cvec (S d) (bt_zero 0)) M 0 M0 (Qle_refl 0) ltac:(lra) Hz). unfold Rm. lra.
Qed.

Lemma G_nonneg : 0 <= G.
Proof. unfold G. rewrite qpow2. change 0 with (inject_Z 0). rewrite <- Zle_Qle. apply Z.pow_nonneg. lia. Qed.

Lemma Lx_nonneg : (0 <= Lx)%Z.
Proof. apply Z.log2_up_nonneg. Qed.

Lemma M_nonneg : 0 <= M.
Proof. unfold M. pose proof (Qabs_nonneg B). lra. Qed.

Lemma a_nonneg : 0 <= a.
Proof. unfold a. pose proof (rq_nonneg (fabs (ivp_rhs ivp)) M). pose proof (rq_nonneg (fabs (ivp_rhs ivp)) (M + 1)). lra. Qed.

Lemma n_ge1 : 1 <= inject_Z (Z.of_nat n).
Proof. change 1 with (inject_Z 1). rewrite <- Zle_Qle. unfold n. lia. Qed.

Lemma n_a : 2 * a * (Qabs T + 1) <= inject_Z (Z.of_nat n).
Proof. unfold n. apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. Qed.

(* c bounds the rounding error per step for every order up to Nmax *)
Lemma round_c i N : (i < S d)%nat -> (N <= Nmax)%nat -> taylor_round L d (fabs_list (ivp_rhs ivp) i N) M + 2 <= c.
Proof.
  intros Hi HN'. unfold c. apply Qplus_le_compat; [|apply Qle_refl].
  apply (Qle_trans _ (round N)); [|apply (fold_max_ge round), in_seq0; lia].
  exact (fold_max_ge (fun i => taylor_round L d (fabs_list (ivp_rhs ivp) i N) M) _ i (in_seq0 i (S d) Hi)).
Qed.

Lemma c_ge2 : 2 <= c.
Proof. unfold c. pose proof (fold_max_nonneg round (seq 0 (S Nmax))). lra. Qed.

Lemma K_nonneg : 0 <= K.
Proof. unfold K. pose proof c_ge2. pose proof (Qmult_le_0_compat _ _ G_nonneg Rm_nonneg). lra. Qed.

Lemma half_pow m : 0 < qpow (1 # 2) m /\ Qeq (qpow 2 m * qpow (1 # 2) m) 1.
Proof.
  induction m as [|m [IH1 IH2]]; [split; reflexivity|]. split.
  - change (0 < (1 # 2) * qpow (1 # 2) m). apply Qmult_lt_0_compat; [reflexivity|auto].
  - change (Qeq (2 * qpow 2 m * ((1 # 2) * qpow (1 # 2) m)) 1).
    transitivity (2 * (1 # 2) * (qpow 2 m * qpow (1 # 2) m)); [ring|rewrite IH2; reflexivity].
Qed.

(* The runs at a precision w with order N and step sizes 2^-j h_max.  g is the number of bits of
   the error bound: the truncation error of a step is at most 2 2^k r h 2^-g = 8 M h 2^-g (guard),
   and h 2^-g >= 2^-w (room). *)
Section Large.
Variables (w g : Z) (N : nat) (j : Z).
Hypothesis g0 : (0 <= g)%Z.
Hypothesis j0 : (0 <= j)%Z.
Hypothesis N1 : (1 <= N)%nat.
Hypothesis NN : (N <= Nmax)%nat.
Hypothesis guard : (g <= (j + 2) * Z.of_nat N)%Z.
Hypothesis room : (Lx + j + g <= w)%Z.
Hypothesis Ga : forall s, (0 <= s)%Z -> (g <= s * Z.of_nat Nmax)%Z -> 4 * a <= e2 s.
Hypothesis Gb : qpow 2 n * (2 * (K * (Qabs T + 1) + I0)) <= e2 g.
Hypothesis Gc : 2 * (L * (2 + M)) <= e2 w.

Lemma gw : (g <= w)%Z. Proof. pose proof Lx_nonneg. lia. Qed.

Lemma w_nonneg : (0 <= w)%Z. Proof. pose proof gw. lia. Qed.

(* the radii rho after time t, with the product P of n factors (1 - a h / n) <= e^(-a t):
   rho P^n <= (K t + I0) 2^-g *)
Definition errinv ss (y : @tuple (S d) Bt) := exists rho P, 0 <= rho /\ 0 <= P /\ P <= 1 /\
  1 - a * time ss / inject_Z (Z.of_nat n) <= P /\ rho * qpow P n * e2 g <= K * time ss + I0 /\
  forall i, (i < S d)%nat -> bt_radius w (tuple_nth i y (bt_zero w)) <= rho.

Lemma errinv_bounded ss y rho P : srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  0 <= rho -> 0 <= P -> P <= 1 -> 1 - a * time ss / inject_Z (Z.of_nat n) <= P ->
  rho * qpow P n * e2 g <= K * time ss + I0 ->
  (forall i, (i < S d)%nat -> bt_radius w (tuple_nth i y (bt_zero w)) <= rho) ->
  rho <= 1 # 2 /\ forall i, (i < S d)%nat -> bounded w (tuple_nth i y (bt_zero w)) (Maj M rho 0).
Proof.
  intros E Tl rho0 P0 P1 Pa HI Hb.
  pose proof a_nonneg as a0. pose proof n_ge1 as n1. pose proof n_a as na. pose proof (time_nonneg ss) as t0.
  pose proof c_ge2 as c2. pose proof (e2_pos g g0) as Eg. pose proof I0_nonneg as i0.
  assert (Ph : 1 # 2 <= P).
  { assert (a * time ss <= (1 # 2) * inject_Z (Z.of_nat n)) by (pose proof (Qle_Qabs T); nra).
    assert (a * time ss / inject_Z (Z.of_nat n) <= 1 # 2) by (apply Qle_shift_div_r; lra). lra. }
  assert (r1 : rho <= 1 # 2).
  { destruct (half_pow n) as [Hp H2]. set (hn := qpow (1 # 2) n) in *.
    assert (PP : hn <= qpow P n) by (apply qpow_mono; [discriminate|auto]).
    assert (X1 : rho * hn * e2 g <= K * (Qabs T + 1) + I0).
    { assert (rho * hn * e2 g <= rho * qpow P n * e2 g) by (apply Qmult_le_compat_r; [apply Qmult_le_compat_nonneg; lra|lra]).
      pose proof (Qle_Qabs T). assert (K * time ss <= K * (Qabs T + 1)) by (apply Qmult_le_l'; [exact K_nonneg|lra]). lra. }
    assert (X2 : 2 * (K * (Qabs T + 1) + I0) <= e2 g * hn).
    { assert (hn * (qpow 2 n * (2 * (K * (Qabs T + 1) + I0))) <= hn * e2 g) by (apply Qmult_le_l; auto).
      assert (Qeq (hn * (qpow 2 n * (2 * (K * (Qabs T + 1) + I0)))) (2 * (K * (Qabs T + 1) + I0))) by (rewrite Qmult_assoc, (Qmult_comm hn), H2; ring).
      lra. }
    apply (Qmult_le_r _ _ (hn * e2 g)); [apply Qmult_lt_0_compat; auto|]. lra. }
  split; [exact r1|]. intros i Hi.
    assert (E' : brun D w N ss = Some y) by (rewrite (brun_run _ _ _ _ NN); exact (srun_run D w N j ss _ _ E)).
    destruct (end_center D Y T B w N ss y w_nonneg NN HY HB Tl E' i Hi) as [He Hc].
    specialize (Hb i Hi). set (b := tuple_nth i y (bt_zero w)) in *.
    pose proof (Qle_Qabs B). unfold bounded. cbn [mc mr mu]. pose proof M_nonneg.
    repeat split; try lra; auto. unfold M. lra.
Qed.

Lemma step_room r : r <= Rm -> (step_size j r + g <= w)%Z.
Proof.
  intros Hr. unfold step_size. assert (Z.log2_up (Qceiling (4 * r)) <= Lx)%Z by (apply Z.log2_up_le_mono, Qceiling_resp_le; lra).
  lia.
Qed.

(* the radii are at most 1 *)
Lemma narrow_ok y rho : 0 <= rho -> rho <= 1 # 2 -> (forall i, (i < S d)%nat -> bounded w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  narrow (d := d) w y = true.
Proof.
  intros r0 r2 Hy. apply forallb_forall. intros i Hi. apply in_seq in Hi. apply Z.leb_le.
  destruct (bE_norm L HL w w_nonneg _ _ (Hy i ltac:(lia))) as [_ [_ [_ R]]].
  cbn [mc mr mu maj_round bt_radius real_ball_size] in R.
  set (en := e (bt_norm w (tuple_nth i y (bt_zero w)))) in *. rewrite (size_ulp w) in R.
  pose proof (e2_pos w w_nonneg) as Ew. pose proof (ulp_p w w_nonneg) as Up. pose proof L4 as l4. pose proof M_nonneg as M0.
  assert (LM : L * (1 + M + rho + 2 * 0) <= L * (2 + M)) by (apply Qmult_le_l'; lra).
  pose proof (Qmult_le_compat_r _ _ (e2 w) R (Qlt_le_weak _ _ Ew)) as R1.
  assert (E1 : Qeq (inject_Z en * ulp w * e2 w) (inject_Z en)) by (rewrite <- Qmult_assoc, Up; ring).
  assert (E2 : Qeq ((rho + (0 + L * (1 + M + rho + 2 * 0)) * ulp w) * e2 w) (rho * e2 w + L * (1 + M + rho + 2 * 0) * (ulp w * e2 w))) by ring.
  rewrite Up in E2. assert (rho * e2 w <= (1 # 2) * e2 w) by (apply Qmult_le_compat_r; lra).
  rewrite Zle_Qle. change (inject_Z en <= e2 w). lra.
Qed.

Lemma errinv_step ss s y y' : srun D w N j ss (ball_y0 D w) = Some y -> time (ss ++ cons s nil) <= T ->
  errinv ss y -> srun D w N j (cons s nil) y = Some y' -> errinv (ss ++ cons s nil) y'.
Proof.
  intros E Tl [rho [P [rho0 [P0 [P1 [Pa [HI Hb]]]]]]] Gs.
  pose proof a_nonneg as a0. pose proof n_ge1 as n1. pose proof c_ge2 as c2. pose proof M_nonneg as M0.
  pose proof (rq_nonneg (fabs (ivp_rhs ivp)) M) as q0. pose proof (rq_nonneg (fabs (ivp_rhs ivp)) (M + 1)) as q1.
  pose proof (e2_pos g g0) as Eg. pose proof (e2_pos w w_nonneg) as Ew.
  cbn [srun] in Gs. destruct next_step as [[s' y1]|] eqn:St; [|discriminate]. apply next_step_run in St as [Es St].
  destruct (Z.eqb_spec s' s) as [->|]; [|discriminate]. injection Gs as ->.
  destruct (step_size_spec N (weight_exp w y) _ g _ s g0 j0
    guard (radius_ge1 w _ _ y w_nonneg) Es) as [s0 [Sg Ctr]].
  set (h := 1 # Z.to_pos (Z.shiftl 1 s)).
  pose proof (h_e2 s s0) as hs. fold h in hs.
  assert (h0 : 0 < h) by reflexivity.
  assert (Ts : Qeq (time (ss ++ cons s nil)) (time ss + h)) by apply time_snoc.
  assert (Tl0 : time ss <= T) by lra.
  destruct (errinv_bounded ss y rho P E Tl0 rho0 P0 P1 Pa HI Hb) as [r2 Hy]. assert (r1 : rho <= 1) by lra.
  (* x = a h <= 1/4 *)
  assert (Es4 : 4 * a <= e2 s) 
    by (apply Ga; [exact s0|]; pose proof NN; nia).
  set (x := a * h).
  assert (x0 : 0 <= x) by (unfold x; nra).
  assert (x4 : x <= 1 # 4).
  { apply (Qmult_le_r _ _ (e2 s) (e2_pos s s0)). unfold x. rewrite <- Qmult_assoc, hs. lra. }
  assert (HrM : 2 * (h * rq d (fabs (ivp_rhs ivp)) M) <= 1) by (unfold x, a in x4; nra).
  assert (HrM1 : 2 * (h * rq d (fabs (ivp_rhs ivp)) (M + 1)) <= 1) by (unfold x, a in x4; nra).
  (* the truncation error is at most 2 G Rm h 2^-g <= 1, and 2^-w <= h 2^-g *)
  destruct (radius_bounded (ivp_rhs ivp) L L4 HL w w_nonneg y M rho M0 rho0 r1 Hy) as [R0 RR]. fold Rm in RR.
  pose proof (step_room _ RR) as Csw. rewrite <- Es in Csw.
  pose proof (weight_le L L4 HL w w_nonneg y M rho M0 r1 Hy) as Kk.
  set (tr := trunc _ _ _ s) in *.
  assert (tr0 : 0 <= tr) by (unfold tr, trunc; apply Qmult_le_0_compat; [apply qpow_nonneg; discriminate|]; apply Qmult_le_0_compat; [discriminate|];
    apply qpow_nonneg, Qmult_le_0_compat; [exact R0|discriminate]).
  assert (Gk : 0 <= qpow 2 (weight_exp w y) <= G).
  { unfold G. rewrite !qpow2. change 0 with (inject_Z 0). rewrite <- !Zle_Qle.
    split; [apply Z.pow_nonneg; lia|apply Z.pow_le_mono_r; lia]. }
  assert (GR : 0 <= G * Rm) by (apply Qmult_le_0_compat; [apply G_nonneg|apply Rm_nonneg]).
  assert (T1 : tr * e2 (s + g) <= 2 * (G * Rm)).
  { apply (Qle_trans _ _ _ Ctr). apply Qmult_le_l'; [discriminate|]. apply Qmult_le_compat_nonneg; split; lra. }
  assert (Kg : K <= e2 g).
  { apply (Qle_trans _ _ _) with (2 := Gb). pose proof I0_nonneg as i0. pose proof (Qabs_nonneg T).
    pose proof K_nonneg as K0.
    assert (N2 : 1 <= qpow 2 n) by (rewrite qpow2; change 1 with (inject_Z 1); rewrite <- Zle_Qle; pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n)); lia).
    assert (K1 : K <= 2 * (K * (Qabs T + 1) + I0)) by nra. set (X := 2 * _) in *. nra. }
  assert (tr1 : tr <= 1).
  { assert (e2 g <= e2 (s + g)) by (apply e2_mono; pose proof g0; pose proof gw; lia).
    apply (Qmult_le_r _ _ (e2 (s + g))); [apply e2_pos; pose proof g0; lia|]. unfold K in Kg. lra. }
  pose proof (step_bound (ivp_rhs ivp) L L4 HL w w_nonneg (Fis_at D Nmax) N y y' M rho s (Fis_at_ok D Nmax) (conj N1 NN)
                M0 rho0 r1 Hy HrM HrM1 tr1 St) as By.
  fold tr in By.
  (* the error dl of a step: dl 2^g <= K h *)
  set (dl := tr + c / e2 w).
  assert (Kd : dl * e2 g <= K * h).
  { assert (Esg : Qeq (e2 (s + g)) (e2 s * e2 g)) by (apply shiftl_add; [exact s0|exact g0]).
    assert (T2 : c / e2 w * e2 (s + g) <= c).
    { assert (e2 (s + g) <= e2 w) by (apply e2_mono; pose proof g0; pose proof gw; lia).
      assert (0 <= c / e2 w) by (apply Qle_shift_div_l; lra).
      assert (c / e2 w * e2 (s + g) <= c / e2 w * e2 w) by (apply Qmult_le_l'; lra).
      assert (Qeq (c / e2 w * e2 w) c) by (field; intros Z0; rewrite Z0 in Ew; discriminate). lra. }
    assert (D1 : dl * (e2 s * e2 g) <= K) by (rewrite <- Esg; unfold dl, K; lra).
    assert (Qeq (dl * e2 g) (dl * (e2 s * e2 g) * h)) by (transitivity (dl * e2 g * (h * e2 s)); [rewrite hs; ring|ring]).
    assert (dl * (e2 s * e2 g) * h <= K * h) by (apply Qmult_le_compat_r; lra). lra. }
  assert (dl0 : 0 <= dl).
  {     assert (0 <= c / e2 w) by (apply Qle_shift_div_l; lra). unfold dl; lra. }
  set (z := inject_Z (Z.of_nat n)) in *.
  exists (rho * (1 + x) + dl), (P * (1 - x / z)).
  assert (Hxz : Qeq (x / z * z) x) by (field; intros Z0; rewrite Z0 in n1; lra).
  assert (xz0 : 0 <= x / z) by (apply Qle_shift_div_l; lra).
  assert (xz : x / z <= 1 # 4) by (apply Qle_shift_div_r; [lra|]; assert (x * 1 <= (1 # 4) * z) by (apply Qmult_le_compat_nonneg; lra); lra).
  rewrite Ts. fold z. repeat split.
  - assert (0 <= rho * (1 + x)) by (apply Qmult_le_0_compat; lra). lra.
  - apply Qmult_le_0_compat; lra.
  - assert (P * (1 - x / z) <= 1 * (1 - x / z)) by (apply Qmult_le_compat_r; lra). lra.
  - assert (zn : ~ z == 0) by (intros Z0; rewrite Z0 in n1; lra).
    assert (E1 : Qeq (a * (time ss + h) / z) (a * time ss / z + x / z)) by (unfold x; field; exact zn).
    rewrite E1. set (A := a * time ss / z) in *. set (X := x / z) in *.
    assert (A0 : 0 <= A) by (apply Qle_shift_div_l; [lra|]; rewrite Qmult_0_l; apply Qmult_le_0_compat; [lra|apply time_nonneg]).
    assert ((1 - A) * (1 - X) <= P * (1 - X)) by (apply Qmult_le_compat_r; lra).
    assert (0 <= A * X) by (apply Qmult_le_0_compat; lra). lra.
  - (* (rho (1 + x) + dl) (P (1 - x/z))^n <= rho P^n + dl, by bernoulli_inv *)
    rewrite qpow_mul. set (QP := qpow P n) in *. set (QX := qpow (1 - x / z) n).
    assert (Gr : (1 + x) * QX <= 1) by (apply bernoulli_inv; [unfold n; lia|auto|fold z; lra]).
    assert (QP0 : 0 <= QP) by (apply qpow_nonneg; auto).
    assert (QP1 : QP <= 1) by (apply qpow_le1; auto).
    assert (QX0 : 0 <= QX) by (apply qpow_nonneg; lra).
    assert (QX1 : QX <= 1) by (apply qpow_le1; lra).
    assert (A1 : rho * (1 + x) * (QP * QX) <= rho * QP).
    { assert (rho * QP * ((1 + x) * QX) <= rho * QP * 1) by (apply Qmult_le_l'; [apply Qmult_le_0_compat; lra|lra]).
      assert (Qeq (rho * (1 + x) * (QP * QX)) (rho * QP * ((1 + x) * QX))) by ring. lra. }
    assert (A2 : dl * (QP * QX) <= dl).
    { assert (QP * QX <= 1 * 1) by (apply Qmult_le_compat_nonneg; split; lra).
      assert (dl * (QP * QX) <= dl * 1) by (apply Qmult_le_l'; lra). lra. }
    assert (Qeq ((rho * (1 + x) + dl) * (QP * QX) * e2 g) (rho * (1 + x) * (QP * QX) * e2 g + dl * (QP * QX) * e2 g)) by ring.
    assert (rho * (1 + x) * (QP * QX) * e2 g <= rho * QP * e2 g) by (apply Qmult_le_compat_r; lra).
    assert (dl * (QP * QX) * e2 g <= dl * e2 g) by (apply Qmult_le_compat_r; lra).
    assert (Qeq (K * (time ss + h) + I0) (K * time ss + I0 + K * h)) by ring.
    lra.
  - intros i Hi. specialize (By i Hi). pose proof (round_c i N Hi NN).
    assert (Ex : Qeq (2 * h * (rq d (fabs (ivp_rhs ivp)) (M + 1) + rq d (fabs (ivp_rhs ivp)) M)) x) by (unfold x, a; ring).
    fold h in By. rewrite Ex in By.
    assert (Eu : Qeq (c / e2 w) (c * ulp w)).
    { pose proof (ulp_p w w_nonneg) as Up. transitivity (c / e2 w * (ulp w * e2 w)); [rewrite Up; ring|field; intros Z0; rewrite Z0 in Ew; discriminate]. }
    assert ((taylor_round L d (fabs_list (ivp_rhs ivp) i N) M + 2) * ulp w <= c * ulp w)
      by (apply Qmult_le_compat_r; [assumption|discriminate]).
    unfold dl. rewrite Eu. lra.
Qed.

Lemma errinv_all ss : forall y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T -> errinv ss y.
Proof.
  induction ss as [|s ss IH] using rev_ind; intros y E Tl.
  - injection E as <-. pose proof (e2_pos w w_nonneg) as Ew. pose proof I0_nonneg as i0.
    exists (I0 / e2 w), 1. repeat split.
    + apply Qle_shift_div_l; lra.
    + discriminate.
    + apply Qle_refl.
    + change (time nil) with 0. assert (Qeq (a * 0 / inject_Z (Z.of_nat n)) 0) by (unfold Qdiv; ring). lra.
    + rewrite qpow_one. change (time nil) with 0.
      assert (e2 g <= e2 w) by (apply e2_mono; pose proof g0; pose proof gw; lia).
      assert (Qeq (I0 / e2 w * 1 * e2 w) I0) by (field; intros Z0; rewrite Z0 in Ew; discriminate).
      assert (0 <= I0 / e2 w) by (apply Qle_shift_div_l; lra).
      assert (I0 / e2 w * 1 * e2 g <= I0 / e2 w * 1 * e2 w) by (apply Qmult_le_l'; lra). lra.
    + intros i Hi. unfold ball_y0. rewrite (tuple_map_nth _ _ _ _ (tuple_nth i (start D) zero)) by auto.
      assert (Eu : Qeq (I0 / e2 w) (I0 * ulp w)).
      { pose proof (ulp_p w w_nonneg) as Up. transitivity (I0 / e2 w * (ulp w * e2 w)); [rewrite Up; ring|field; intros Z0; rewrite Z0 in Ew; discriminate]. }
      rewrite Eu. change (time nil) with 0 in Tl.
      assert (In : in_interval (inject_Q 0) (inject_Q T) (inject_Q 0 : CRcarrier CR)) by (split; [apply le_refl|apply Qle; exact Tl]).
      pose proof (HB _ In i ltac:(lia)) as Bi.
      assert (Sb : CRle CR (norm (tuple_nth i (start D) zero)) (inject_Q (Qabs B))).
      { apply (le_trans _ (norm (tuple_nth i (Y (inject_Q 0)) zero))).
        - assert (E0 : SetoidClass.equiv (tuple_nth i (start D) zero) (tuple_nth i (Y (inject_Q 0)) zero)) by (apply tuple_nth_proper; [symmetry; exact (fst HY)|reflexivity]).
          rewrite E0. apply le_refl.
        - apply (le_trans _ _ _ Bi). apply Qle, Qle_Qabs. }
      rewrite (tuple_nth_indep (start D) i _ zero) by auto.
      apply (Qle_trans _ _ _ (approx_radius w _ _ w_nonneg Sb)). pose proof (Qabs_nonneg B).
      apply Qmult_le_compat_r; [|discriminate]. unfold I0. apply Qmult_le_compat_r; [|lra].
      pose proof (Qle_Qabs (bt_loss (Bt := Bt))). unfold L. lra.
  - rewrite srun_snoc in E. destruct (srun D w N j ss (ball_y0 D w)) as [y1|] eqn:E1; [|discriminate].
    assert (Tl0 : time ss <= T).
    { rewrite time_snoc in Tl. assert (0 < 1 # Z.to_pos (Z.shiftl 1 s)) by reflexivity. lra. }
    exact (errinv_step ss s y1 y E1 Tl (IH y1 eq_refl Tl0) E).
Qed.
(* every run before T can be extended by a step *)
Lemma step_choice ss y : srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y').
Proof.
  intros E Tl. set (r := radius w (weight_exp w y) (ball_rhs w d (ivp_rhs ivp)) y).
  destruct (errinv_all ss y E Tl) as [rho [P [rho0 [P0 [P1 [Pa [HI Hb]]]]]]].
  destruct (errinv_bounded ss y rho P E Tl rho0 P0 P1 Pa HI Hb) as [r2 Hy]. assert (r1 : rho <= 1) by lra.
  destruct (radius_bounded (ivp_rhs ivp) L L4 HL w w_nonneg y M rho M_nonneg rho0 r1 Hy) as [R0 RR]. fold Rm r in RR, R0.
  rewrite next_step_ok, (narrow_ok y rho rho0 r2 Hy). cbv zeta. fold r.
  pose proof (step_room r RR) as Sw. pose proof g0 as gn. pose proof w_nonneg as wn. set (s := step_size j r) in *.
  destruct (step_exp r) as [L0 L1].
  assert (Ls : (Z.log2_up (Qceiling (4 * r)) <= s)%Z) by (pose proof j0; unfold s, step_size; lia).
  set (Lr := Z.log2_up (Qceiling (4 * r))) in *. assert (s0 : (0 <= s)%Z) by lia.
  (* q = r 2^-s <= 1/4 *)
  assert (q4 : r * (1 # Z.to_pos (Z.shiftl 1 s)) <= 1 # 4).
  { assert (e2 Lr <= e2 s) by (apply e2_mono; lia).
    apply (Qmult_le_r _ _ (e2 s) (e2_pos s s0)). rewrite <- Qmult_assoc, h_e2 by exact s0. lra. }
  unfold step, step_at. cbv zeta. fold r.
  assert (C' : (Qle_bool (r * (1 # Z.to_pos (Z.shiftl 1 s))) (1 # 4) && Z.leb 0 s && Z.leb s w)%bool = true).
  { rewrite !andb_true_iff, !Z.leb_le, Qle_bool_iff. repeat split; [exact q4|lia|lia]. }
  rewrite C'. eexists _, _. reflexivity.
Qed.
End Large.

(* there is a number c0 of bits such that every run before T can be extended by a step, if the
   guard bits (j + 2) N of the truncation error are at least c0 and w is at least j + c0 *)
Lemma params_large : exists c0, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c0 <= (j + 2) * Z.of_nat N)%Z -> (c0 + j <= w)%Z ->
  (0 <= w)%Z /\ forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y').
Proof.
  destruct (e2_large (4 * a)) as [j1 [j10 J1]].
  destruct (e2_large (qpow 2 n * (2 * (K * (Qabs T + 1) + I0)))) as [j2 [j20 J2]].
  destruct (e2_large (2 * (L * (2 + M)))) as [j3 [j30 J3]].
  pose proof Lx_nonneg as l0. set (g := Z.max (j1 * Z.of_nat Nmax) j2). assert (g0 : (0 <= g)%Z) by lia.
  exists (Lx + g + j3)%Z. intros w N j [N1 NN] j0 Hg Hw. split; [lia|].
  apply (step_choice w g N j); auto; try lia.
  - intros s s0 Hs. apply (Qle_trans _ _ _ J1), e2_mono. nia.
  - apply (Qle_trans _ _ _ J2), e2_mono. lia.
  - apply (Qle_trans _ _ _ J3), e2_mono. lia.
Qed.

Lemma run_extends_bounded : exists c0, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c0 <= (j + 2) * Z.of_nat N)%Z -> (c0 + j <= w)%Z ->
  forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
  exists s y', srun D w N j (ss ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  destruct params_large as [c0 Hc]. exists c0. intros w N j HN' j0 Hg Hw ss y E Tl.
  destruct (proj2 (Hc w N j HN' j0 Hg Hw) ss y E Tl) as [s [y' St]].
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

(* the result true means that the steps reach T *)
Lemma steps_time w N j : forall k l tn y,
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  let '(b, l') := approx_run (ivp := ivp) D T w N j k l tn y in b = true -> T <= time (map fst l').
Proof.
  unfold approx_run. induction k as [|k IH]; intros l tn y Tn; cbn [approx_run_with]; unfold rev'; rewrite <- !rev_alt;
    (destruct Qle_bool eqn:Q; [intros _; rewrite <- Tn; apply Qle_bool_iff, Q|]); [discriminate|].
  destruct next_step as [[s y']|] eqn:St; [|discriminate]. apply next_step_run, proj2, step_exp_range in St.
  apply IH. cbn [rev]. rewrite map_app. apply time_step; [exact St|exact Tn].
Qed.

(* if every step before T succeeds, then enough steps reach T, as their size is at least 2^-w *)
Lemma steps_reach w N j : (0 <= w)%Z ->
  (forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
     exists s y', next_step (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) w N j y = Some (s, y')) ->
  forall k l tn y,
  srun D w N j (map fst (rev l)) (ball_y0 D w) = Some y ->
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (map fst (rev l))) ->
  T <= time (map fst (rev l)) + inject_Z (Z.of_nat k) * (1 # Z.to_pos (Z.shiftl 1 w)) ->
  fst (approx_run (ivp := ivp) D T w N j k l tn y) = true.
Proof.
  intros w0 SC. unfold approx_run. induction k as [|k IH]; intros l tn y E Tn Hk; cbn [approx_run_with];
    destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q; try reflexivity;
    apply not_true_iff_false in Q; rewrite Qle_bool_iff, Tn in Q; apply Qnot_le_lt in Q.
  { change (inject_Z (Z.of_nat 0)) with 0 in Hk. lra. }
  destruct (SC _ y E (Qlt_le_weak _ _ Q)) as [s [y' St]]. rewrite St.
  pose proof (step_exp_range _ _ _ _ _ _ _ (proj2 (next_step_run _ _ _ _ _ _ _ _ St))) as Ss.
  apply IH; cbn [rev]; rewrite map_app; cbn [map fst].
  - rewrite srun_snoc, E. cbn [srun]. rewrite St, Z.eqb_refl. reflexivity.
  - apply time_step; [exact Ss|exact Tn].
  - rewrite time_snoc. rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus in Hk. change (inject_Z 1) with 1 in Hk.
    assert (1 # Z.to_pos (Z.shiftl 1 w) <= 1 # Z.to_pos (Z.shiftl 1 s)).
    { apply inv_le; [lia|]. rewrite <- (h_e2 w) by lia. apply Qmult_le_l'; [discriminate|apply e2_mono; lia]. }
    lra.
Qed.

(* the precision and j after m attempts, without the bound on the precision *)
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

(* the order is Nmax after at most Nmax attempts, and then every attempt increases j *)
Lemma attempt_j m p : forall w j, (20 <= w)%Z -> (3 * Z.of_nat Nmax <= w + 10 * Z.of_nat p)%Z ->
  (j + Z.of_nat m <= snd (attempt (p + m) w j))%Z.
Proof.
  induction p as [|p IH]; intros w j W Hp.
  - cbn [Nat.add]. revert w j W Hp. induction m as [|m IHm]; intros w j W Hp; cbn [attempt]; [cbn [snd]; lia|].
    pose proof (grow w W).
    assert (Ej : next_j (Nmax := Nmax) w j = (j + 1)%Z).
    { unfold next_j. replace (order Nmax w) with Nmax; [rewrite Nat.eqb_refl; reflexivity|].
      unfold order. pose proof (Z.div_le_upper_bound (- w) 3 (- Z.of_nat Nmax) ltac:(lia) ltac:(lia)). lia. }
    rewrite Ej. specialize (IHm (3 * w / 2)%Z (j + 1)%Z ltac:(lia) ltac:(lia)). lia.
  - cbn [Nat.add attempt]. pose proof (grow w W). pose proof (next_j_range w j).
    specialize (IH (3 * w / 2)%Z (next_j (Nmax := Nmax) w j) ltac:(lia) ltac:(lia)). lia.
Qed.

(* the solver reaches T at the latest at attempt m, if the steps with the parameters of this
   attempt reach T *)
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

(* if the solution of the IVP exists on [0, T] and is bounded by B there, then choose_steps
   reaches T if the bounds wmax on the precision and k on the number of steps are large enough *)
Theorem solver_reaches_bounded : exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat ->
  T <= time (snd (choose_steps D T k wmax)).
Proof.
  destruct params_large as [c0 Hc]. set (w := start_prec (ivp := ivp) D T).
  assert (W : (20 <= w)%Z) by (unfold w, start_prec; lia).
  set (m := (Nmax + Z.to_nat c0)%nat).
  pose proof (attempt_range m w 0 W) as Rg. pose proof (attempt_j (Z.to_nat c0) Nmax w 0 W ltac:(lia)) as Rj. fold m in Rj.
  destruct (attempt m w 0) as [w' j'] eqn:Ea. cbn [fst snd] in Rg, Rj.
  assert (ON : (1 <= order Nmax w' <= Nmax)%nat) by (split; [apply order_pos; [exact HN|lia]|apply order_le]).
  destruct (Hc w' (order Nmax w') j' ON ltac:(lia) ltac:(nia) ltac:(lia)) as [w0 SC].
  exists w', (Z.to_nat (Qceiling (T * e2 w'))). intros wmax k Hw Hk.
  assert (Es : snd (choose_steps (ivp := ivp) D T k wmax) = map fst (snd (solve (ivp := ivp) D T k wmax)))
    by (unfold choose_steps; destruct solve; reflexivity).
  rewrite Es. unfold solve. fold w. rewrite Z.max_r, Z.min_l by lia.
  apply (raise_prec_reach k wmax m); [exact W|lia|]. rewrite Ea. split; [exact Hw|].
  apply steps_reach; try reflexivity; [exact w0|exact SC|].
  change (time (map fst (rev nil))) with 0. rewrite Qplus_0_l.
  apply (Qmult_le_r _ _ (e2 w')); [apply e2_pos; lia|]. rewrite <- Qmult_assoc, h_e2, Qmult_1_r by lia.
  apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia.
Qed.
End Reach.

(* if the IVP has a solution on [0, T], then choose_steps reaches T if the bounds wmax on the
   precision and k on the number of steps are large enough: the solution is bounded on [0, T]
   (solution_bound) *)
Section Reaches.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)} `{BZ : !BallSize Bt} `{BB : !BoundedRounding Bt} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{SS : !SizeSound (CR := CR) (E := Ev) (Bt := Bt)}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound Cf Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

Lemma bounded_solution (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists B, forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
    CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).
Proof.
  intros HY.
  destruct (solution_bound (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (poly_field_lip d (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (inject_Q T) Y (snd HY)) as [B [_ HB]].
  exists B. intros t It i Hi. rewrite (tuple_nth_default (Y t) i zero (vzero (CR := CR))) by lia.
  assert (Hi' : (i < S d)%nat) by lia.
  exact (CRle_trans _ _ _ (norm_le_max_norm (CR := CR) (Y t) i Hi') (HB t It)).
Qed.

Lemma run_extends (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists c, forall w N j, (1 <= N <= Nmax)%nat -> (0 <= j)%Z -> (c <= (j + 2) * Z.of_nat N)%Z -> (c + j <= w)%Z ->
    forall ss y, srun D w N j ss (ball_y0 D w) = Some y -> time ss <= T ->
    exists s y', srun D w N j (ss ++ cons s nil) (ball_y0 D w) = Some y'.
Proof.
  intros HY. destruct (bounded_solution Y T HY) as [B HB].
  exact (run_extends_bounded D HN Y T B HY HB).
Qed.

Theorem solver_reaches (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> T <= time (snd (choose_steps D T k wmax)).
Proof.
  intros HY. destruct (bounded_solution Y T HY) as [B HB].
  exact (solver_reaches_bounded D HN Y T B HY HB).
Qed.

(* a solution on [0, T] exists if and only if choose_steps reaches T for some bounds; given
   that such bounds exist, they are found by trying wmax = k = 0, 1, 2, ... *)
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

(* the real instance (ballreal.v) *)
Corollary solver_reaches_real {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax) (HN : (1 <= Nmax)%nat)
  (Y : BR -> @tuple (S d) BR) (T : Q) :
  ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> T <= time (snd (choose_steps (Bt := ball) D T k wmax)).
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := ball) D HN Y T). Qed.
