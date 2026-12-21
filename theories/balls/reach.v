(* The solver reaches every time up to which the solution exists and is bounded, for balls
   Bt over a normed algebra E and coefficients C (ballsolver.v); real balls are an instance.

   Bounds for ball computations: a ball b at precision w is bounded by x = (mc, mr, mu)
   if |center| <= mc + mu 2^-w and radius <= mr + mu 2^-w (BallSize, BallBounds).  Bounds of the results of the
   ball operations are computed by the same operations on bounds (maj_rawRing), so the
   generic polynomial functions on bounds bound the ball computations (transfer.v). *)
From Stdlib Require Import ZArith QArith Qabs Qminmax Qround Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib.Reals.Abstract Require Import ConstructiveReals ConstructiveMinMax.
Require Import qpower liederiv formalsolution brealcr algebra archimedean tuple polynomial polyivp qfield realpowers seriesproduct intervalproj polystep ball algebraball transfer taylorstep ballstep qr ballsolver breal ballreal.
Require Import coqreals normedspace normedalgebra derivative odesolution odecorrect uniqueness.
Local Open Scope Q_scope.

Record maj := Maj { mc : Q; mr : Q; mu : Q }.

#[global] Instance maj_setoid : Setoid maj.
Proof. exists (@eq maj). split; auto. intros a b c -> ->; auto. Defined.

Definition maj_add a b := Maj (mc a + mc b) (mr a + mr b) (mu a + mu b).
Definition maj_mul a b := Maj (mc a * mc b) (mc a * mr b + mr a * mc b + mr a * mr b)
  (2 * (mu a * (mc b + mr b) + (mc a + mr a) * mu b) + 3 * (mu a * mu b) + 3).
Definition maj_max a b := Maj (Qmax (mc a) (mc b)) (Qmax (mr a) (mr b)) (Qmax (mu a) (mu b)).

#[global] Instance maj_rawRing : @RawRing maj _ :=
  {| zero := Maj 0 0 0; one := Maj 1 0 0; add := maj_add; mul := maj_mul |}.
#[global] Instance maj_rawRingWithOpp : @RawRingWithOpp maj _ _ := {| opp := fun a => a |}.
(* inv_approx and upper are not used by the balls *)
#[global] Instance maj_rawFieldOps : @RawFieldOps maj _ _ _ :=
  {| inject_Q := fun q => Maj (Qabs q) 0 1; abs := fun a => a; max := maj_max;
     inv_approx := fun a => a; upper := fun _ => O |}.

(* the products, in Q *)
Lemma mul_center_Q (p a1 a2 d1 d2 k1 k2 M1 M2 S : Q) : (1 <= p -> 0 <= a1 -> 0 <= a2 -> 0 <= d1 -> 0 <= d2 ->
  0 <= k1 -> 0 <= k2 -> 0 <= M1 -> 0 <= M2 -> M1 <= p * a1 + k1 -> M2 <= p * a2 + k2 -> p * S <= M1 * M2 + 2 * p ->
  S <= p * (a1 * a2) + (2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) + 3))%Q.
Proof.
  intros. assert (G1 : M1 * M2 <= (p * a1 + k1) * (p * a2 + k2)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G4 : k1 * k2 <= p * (k1 * k2)) by (assert (0 <= k1 * k2) by nra; nra).
  set (Z := 2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) + 3 - (a1 * k2 + k1 * a2 + k1 * k2 + 2)).
  assert (HZ : 0 <= Z) by (unfold Z; nra). assert (0 <= p * Z) by nra.
  apply (Qmult_le_l _ _ p); [lra|]. unfold Z in *. nra.
Qed.

Lemma mul_radius_Q (p a1 a2 d1 d2 k1 k2 M1 M2 E1 E2 E : Q) : (1 <= p -> 0 <= a1 -> 0 <= a2 -> 0 <= d1 -> 0 <= d2 ->
  0 <= k1 -> 0 <= k2 -> 0 <= M1 -> 0 <= M2 -> 0 <= E1 -> 0 <= E2 ->
  M1 <= p * a1 + k1 -> M2 <= p * a2 + k2 -> E1 <= p * d1 + k1 -> E2 <= p * d2 + k2 ->
  p * E <= M1 * E2 + M2 * E1 + E1 * E2 + 3 * p ->
  E <= p * (a1 * d2 + d1 * a2 + d1 * d2) + (2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) + 3))%Q.
Proof.
  intros. assert (G1 : M1 * E2 <= (p * a1 + k1) * (p * d2 + k2)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G2 : M2 * E1 <= (p * a2 + k2) * (p * d1 + k1)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G3 : E1 * E2 <= (p * d1 + k1) * (p * d2 + k2)) by (apply Qmult_le_compat_nonneg; lra).
  assert (G4 : 3 * (k1 * k2) <= p * (3 * (k1 * k2))) by (assert (0 <= k1 * k2) by nra; nra).
  set (Z := 2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) + 3 - (a1 * k2 + 2 * (k1 * d2) + a2 * k1 + 2 * (k2 * d1) + 3) - 3 * (k1 * k2)).
  assert (HZ : 0 <= Z) by (unfold Z; nra). assert (0 <= p * Z) by nra.
  apply (Qmult_le_l _ _ p); [lra|]. unfold Z in *. nra.
Qed.
Section Bounded.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let p := inject_Z (Z.shiftl 1 w).

Lemma p_ge1 : (1 <= p)%Q.
Proof.
  unfold p. change 1%Q with (inject_Z 1). rewrite <- Zle_Qle, Z.shiftl_1_l.
  assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

(* with u = 2^-w, times 2^w *)
Definition bounded (b : ball) (x : maj) : Prop :=
  (0 <= mc x /\ 0 <= mr x /\ 0 <= mu x)%Q /\ (0 <= e b)%Z /\
  (inject_Z (Z.abs (m b)) <= p * mc x + mu x)%Q /\ (inject_Z (e b) <= p * mr x + mu x)%Q.

Lemma bounded_weaken b x y : bounded b x -> (mc x <= mc y)%Q -> (mr x <= mr y)%Q -> (mu x <= mu y)%Q ->
  bounded b y.
Proof.
  pose proof p_ge1. intros [[? [? ?]] [? [Hc Hr]]] ? ? ?. repeat split; try lia; try lra; nra.
Qed.

Lemma bounded_zero : bounded (bzero) (Maj 0 0 0).
Proof. repeat split; simpl; try lra; try lia; change (inject_Z 0) with 0%Q; lra. Qed.

Lemma bounded_one : bounded (bone w) (Maj 1 0 0).
Proof.
  repeat split; cbn [m e mc mr mu bone]; try lra; try lia; [|change (inject_Z 0) with 0%Q; lra].
  unfold p. rewrite Z.abs_eq by (rewrite Z.shiftl_1_l; apply Z.pow_nonneg; lia). lra.
Qed.

Lemma bounded_add a b x y : bounded a x -> bounded b y -> bounded (badd a b) (maj_add x y).
Proof.
  intros [[? [? ?]] [? [? ?]]] [[? [? ?]] [? [? ?]]]. unfold bounded, badd, maj_add; cbn [m e mc mr mu].
  repeat split; try lra; try lia; rewrite ?inject_Z_plus; [|lra].
  apply (Qle_trans _ (inject_Z (Z.abs (m a)) + inject_Z (Z.abs (m b)))); [|lra].
  rewrite <- inject_Z_plus, <- Zle_Qle. lia.
Qed.

Lemma bounded_abs a x : bounded a x -> bounded (babs a) x.
Proof. unfold babs. intros [H [H' [Hc Hr]]]. repeat split; try apply H; cbn [m e]; auto. rewrite Z.abs_idemp. auto. Qed.

Lemma bounded_max a b x y : bounded a x -> bounded b y -> bounded (bmax a b) (maj_max x y).
Proof.
  intros [[? [? ?]] [? [Ca Ra]]] [[? [? ?]] [? [Cb Rb]]]. unfold bounded, bmax, maj_max; cbn [m e mc mr mu].
  pose proof p_ge1.
  assert (M : forall s t s' t' : Q, (s <= s')%Q -> (t <= t')%Q -> (p * s + t <= p * s' + t')%Q) by (intros; nra).
  repeat split; try (apply Q.max_le_iff; lra); try lia.
  - destruct (Z.max_spec (m a) (m b)) as [[_ ->]|[_ ->]].
    + eapply Qle_trans; [apply Cb|]. apply M; [apply Q.le_max_r|apply Q.le_max_r].
    + eapply Qle_trans; [apply Ca|]. apply M; [apply Q.le_max_l|apply Q.le_max_l].
  - destruct (Z.max_spec (e a) (e b)) as [[_ ->]|[_ ->]].
    + eapply Qle_trans; [apply Rb|]. apply M; [apply Q.le_max_r|apply Q.le_max_r].
    + eapply Qle_trans; [apply Ra|]. apply M; [apply Q.le_max_l|apply Q.le_max_l].
Qed.

Lemma bounded_of_Q q a : (Qabs q <= a)%Q -> bounded (of_Q w q) (Maj a 0 1).
Proof.
  intros A. pose proof (Qabs_nonneg q). pose proof p_ge1.
  unfold bounded, of_Q. cbn [m e mc mr mu]. repeat split; try lra; try lia.
  pose proof (Qfloor_le (q * p)) as F1. pose proof (Qlt_floor (q * p)) as F2.
  unfold p in *. set (f := Qfloor _) in *. fold p in F1, F2 |- *. rewrite inject_Z_plus in F2.
  - change (inject_Z (Z.abs f)) with (Qabs (inject_Z f)). change (inject_Z 1) with 1%Q in F2.
    fold p in H0. apply Qabs_Qle_condition.
    destruct (Qlt_le_dec q 0) as [L|L]; [rewrite Qabs_neg in A by lra|rewrite Qabs_pos in A by lra]; split; nra.
  - change (inject_Z 1) with 1%Q. lra.
Qed.

Lemma shr_abs x : (Z.shiftl 1 w * Z.abs (shr w x) <= Z.abs x + Z.shiftl 1 w)%Z.
Proof. pose proof (shr_spec w w0 x). destruct (Z.abs_spec (shr w x)) as [[? ->]|[? ->]]; nia. Qed.

Lemma shr_up_lt x : (Z.shiftl 1 w * shr_up w x < x + Z.shiftl 1 w)%Z.
Proof. unfold shr_up. pose proof (shr_spec w w0 (- x)) as H. unfold shr in H. nia. Qed.

Lemma bounded_mul a b x y : bounded a x -> bounded b y -> bounded (bmul w a b) (maj_mul x y).
Proof.
  intros [[? [? ?]] [? [Ca Ra]]] [[? [? ?]] [? [Cb Rb]]]. pose proof p_ge1.
  assert (P0 : (0 < Z.shiftl 1 w)%Z) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  set (X := (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)%Z).
  assert (X0 : (0 <= X)%Z) by (unfold X; nia).
  pose proof (shr_up_spec w w0 X). pose proof (shr_up_lt X). pose proof (shr_abs (m a * m b)).
  unfold bounded, bmul, maj_mul; cbn [m e mc mr mu]. fold X.
  repeat split; try nra; try nia.
  - apply (mul_center_Q p _ _ (mr x) (mr y) _ _ (inject_Z (Z.abs (m a))) (inject_Z (Z.abs (m b)))); auto;
      try (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
    unfold p. change 2 with (inject_Z 2). rewrite <- !inject_Z_mult, <- inject_Z_plus, <- Zle_Qle, <- Z.abs_mul. lia.
  - apply (mul_radius_Q p _ _ _ _ _ _ (inject_Z (Z.abs (m a))) (inject_Z (Z.abs (m b))) (inject_Z (e a)) (inject_Z (e b)));
      auto; try (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
    unfold p. change 3 with (inject_Z 3).
    rewrite <- !inject_Z_mult, <- !inject_Z_plus, <- Zle_Qle. unfold X in *. lia.
Qed.
Lemma Qmake_mul_p X P : (0 < P)%Z -> Qeq ((X # Z.to_pos P) * inject_Z P) (inject_Z X).
Proof.
  intros H. assert (E : Zpos (Z.to_pos P) = P) by (apply Z2Pos.id; lia). rewrite <- E at 2.
  unfold inject_Z, QArith_base.Qmult, Qeq. cbn [Qnum Qden]. rewrite ?Pos.mul_1_r, ?Pos2Z.inj_mul. nia.
Qed.

Lemma sup_bounded b x : bounded b x -> sup w b <= mc x + mr x + 2 * mu x.
Proof.
  intros [[? [? ?]] [? [C R]]]. pose proof p_ge1. unfold sup.
  assert (P0 : (0 < Z.shiftl 1 w)%Z) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  assert (E := Qmake_mul_p (Z.abs (m b) + e b) _ P0). fold p in E.
  apply (Qmult_le_r _ _ p); [lra|]. rewrite E, inject_Z_plus. nra.
Qed.
End Bounded.

(* sizes of balls b of an algebra at precision w: bt_m b 2^-w bounds the norm of the center
   and bt_e b 2^-w is the radius.  boundedE is bounded for these sizes *)
Class BallSize (Bt : Type) := { bt_m : Bt -> Z; bt_e : Bt -> Z }.
#[global] Instance real_ball_size : BallSize ball := {| bt_m := fun b => Z.abs (m b); bt_e := e |}.

Definition boundedE {Bt} `{BallSize Bt} w (b : Bt) (x : maj) : Prop :=
  (0 <= mc x /\ 0 <= mr x /\ 0 <= mu x)%Q /\ (0 <= bt_e b)%Z /\
  (inject_Z (bt_m b) <= inject_Z (Z.shiftl 1 w) * mc x + mu x)%Q /\
  (inject_Z (bt_e b) <= inject_Z (Z.shiftl 1 w) * mr x + mu x)%Q.

Lemma boundedE_real w (b : ball) x : boundedE w b x <-> bounded w b x.
Proof. reflexivity. Qed.

Lemma boundedE_weaken {Bt} `{BallSize Bt} w (w0 : (0 <= w)%Z) (b : Bt) x y : boundedE w b x ->
  (mc x <= mc y)%Q -> (mr x <= mr y)%Q -> (mu x <= mu y)%Q -> boundedE w b y.
Proof.
  pose proof (p_ge1 w w0). intros [[? [? ?]] [? [Hc Hr]]] ? ? ?. repeat split; try lia; try lra; nra.
Qed.

(* the bounds of the operations on balls of an algebra, with the rounding of real balls:
   the results are bounded by the same operations on bounds as for real balls *)
Class BallBounds (Bt : Type) `{BO : BallOps Bt} `{BZ : BallSize Bt} := {
  bE_zero w : boundedE w (bt_zero w) (Maj 0 0 0);
  bE_one w : (0 <= w)%Z -> boundedE w (bt_one w) (Maj 1 0 0);
  bE_add w a b x y : boundedE w a x -> boundedE w b y -> boundedE w (bt_add w a b) (maj_add x y);
  bE_mul w a b x y : (0 <= w)%Z -> boundedE w a x -> boundedE w b y -> boundedE w (bt_mul w a b) (maj_mul x y);
  bE_act w c b x y : (0 <= w)%Z -> bounded w c x -> boundedE w b y -> boundedE w (bt_act w c b) (maj_mul x y);
  bE_norm w b x : boundedE w b x -> bounded w (bt_norm w b) x;
  bE_widen w b r : bt_m (bt_widen w b r) = bt_m b /\ bt_e (bt_widen w b r) = (bt_e b + r)%Z }.

#[global] Instance real_ball_bounds : BallBounds ball.
Proof.
  constructor; cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen real_ball_ops].
  - intros w. apply bounded_zero.
  - intros w w0. apply bounded_one.
  - intros w a b x y. apply bounded_add.
  - intros w a b x y w0. apply bounded_mul; auto.
  - intros w c b x y w0. apply bounded_mul; auto.
  - intros w b x. apply bounded_abs.
  - intros w b r. split; reflexivity.
Qed.

(* the bounds of the centers, and of centers plus radii, are the same functions on Q
   (for computations with nonnegative rational constants) *)
Section Exact.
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
  2 * (k1 * (a2 + d2) + (a1 + d1) * k2) + 3 * (k1 * k2) + 3 <=
  2 * (k1' * (a2' + d2') + (a1' + d1') * k2') + 3 * (k1' * k2') + 3.
Proof.
  intros. assert (d1 <= d1') by nra. assert (d2 <= d2') by nra.
  assert (T1 : k1 * (a2 + d2) <= k1' * (a2' + d2')) by (apply Qmult_le_compat_nonneg; lra).
  assert (T2 : (a1 + d1) * k2 <= (a1' + d1') * k2') by (apply Qmult_le_compat_nonneg; lra).
  assert (T3 : k1 * k2 <= k1' * k2') by (apply Qmult_le_compat_nonneg; lra).
  lra.
Qed.

Lemma Rs_ops : Rs zero zero /\ Rs one one /\
  (forall a b a' b', Rs a b -> Rs a' b' -> Rs (add a a') (add b b')) /\
  (forall a b a' b', Rs a b -> Rs a' b' -> Rs (mul a a') (mul b b')) /\
  (forall q, 0 <= q -> Rs (inject_Q q) (inject_Q q)).
Proof.
  unfold Rs; simpl; repeat split; intros; try lra;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try lra; try nra;
    try (apply scale_mul_r; lra); try (apply scale_mul_u; lra); apply Qabs_nonneg.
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

Definition cst (a : Q) := Maj a 0 1.

(* the radius after evaluating a Taylor polynomial: the Taylor polynomial of order N on
   balls at precision w, with coefficients bounded by L, at a ball y with centers <= M and
   radii <= rho, at the step size 2^-s *)
Section TaylorRadius.
Context {Bt : Type} `{BB : BallBounds Bt}.
#[local] Existing Instance bt_setoid.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
#[local] Instance tr_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance tr_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance tr_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Instance tr_bt_ring : @RawRing Bt _ := bt_rawRing w.

Variable d : nat.
Variables (L : list (@mpoly Q (S d))) (Lb : list (@mpoly Bt (S d))).
Hypothesis HL : Forall2 (mrel (fun a b => 0 <= a /\ boundedE w b (cst a)) (S d)) L Lb.
Variables (y : @tuple (S d) Bt) (M rho : Q) (s : Z).
Hypotheses (M0 : 0 <= M) (rho0 : 0 <= rho) (rho1 : rho <= 1) (s0 : (0 <= s)%Z) (sw : (s <= w)%Z).
Hypothesis Hy : forall i, (i < S d)%nat -> boundedE w (tuple_nth i y (bt_zero w)) (Maj M rho 0).

Let h := Qmake 1 (Z.to_pos (Z.shiftl 1 s)).
Let Lm := map (mpoly_map cst) L.

(* the Taylor polynomial on Q at the point (x, ..., x) *)
Definition taylor_at (x : Q) := eval_poly (taylor_coeffs L (cvec (S d) x)) h.

(* the rounding part, for radius 1 and step size 1 *)
Definition taylor_round := mu (eval_poly (taylor_coeffs Lm (cvec (S d) (Maj M 1 0))) (Maj 1 0 0)).

Lemma bounded_h : bounded w (B (Z.shiftl 1 (w - s)) 0) (Maj h 0 0).
Proof.
  unfold bounded, h. cbn [m e mc mr mu]. rewrite !Z.shiftl_1_l.
  assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia).
  assert (E : (2 ^ w = 2 ^ (w - s) * 2 ^ s)%Z) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  repeat split; try lra; try lia.
  - unfold QArith_base.Qle; simpl; lia.
  - rewrite Z.abs_eq by (apply Z.pow_nonneg; lia). rewrite E.
    unfold QArith_base.Qle, QArith_base.Qmult, QArith_base.Qplus. simpl. rewrite Pos.mul_1_r, Z2Pos.id by lia. nia.
  - change (inject_Z 0) with 0. lra.
Qed.

(* the value of the Taylor polynomial on balls at the step size 2^-s *)
Definition taylor_ball := taylor_value_with (bt_act w) (fun k c => bt_act w (inv_fact k) c) Lb y (B (Z.shiftl 1 (w - s)) 0).

Lemma taylor_radius :
  inject_Z (bt_e taylor_ball) <=
  inject_Z (Z.shiftl 1 w) * (rho * (taylor_at (M + 1) - taylor_at M)) + taylor_round.
Proof.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  set (X := eval_poly (taylor_coeffs Lm (cvec (S d) (Maj M rho 0))) (Maj h 0 0)).
  set (X1 := eval_poly (taylor_coeffs Lm (cvec (S d) (Maj M 1 0))) (Maj h 0 0)).
  (* the ball result is bounded by X *)
  assert (IF : forall k, bounded w (inv_fact k : ball) (inv_fact k : maj)).
  { induction k as [|k IH]; [apply bounded_one|].
    change (bounded w (bmul w (of_Q w (1 # Pos.of_nat (S k))) (inv_fact k)) (maj_mul (Maj (Qabs (1 # Pos.of_nat (S k))) 0 1) (inv_fact k))).
    apply bounded_mul; auto. apply bounded_of_Q; auto. apply Qle_refl. }
  assert (BX : boundedE w taylor_ball X).
  { unfold taylor_ball, taylor_value_with.
    apply (eval_poly_act_rel (boundedE w) (bounded w) (bt_act w) mul); [apply bE_zero|intros; apply bE_add; auto|intros; apply bE_act; auto| |apply bounded_h].
    apply (taylor_coeffs_with_rel (boundedE w)); [apply bE_zero|apply bE_one; auto|intros; apply bE_add; auto|intros; apply bE_mul; auto| | |].
    - intros k a b H. apply bE_act; auto.
    - apply (Forall2_mrel_map (fun a b => 0 <= a /\ boundedE w b (cst a))); [intros a b [_ H]; exact H|exact HL].
    - intros i Hi a b. rewrite (tuple_nth_indep y i a (bt_zero w)) by auto.
      unfold cvec. destruct (seq_to_tuple _ _) as [t T]. cbn [proj1_sig].
      rewrite (tuple_nth_indep t i b (Maj M rho 0)), T by auto. apply Hy; auto. }
  destruct (Rs_ops rho rho0 rho1) as [S0 [S1 [Sa [Sm SQ]]]].
  assert (Lr : Forall2 (mrel (Rs rho) (S d)) Lm Lm).
  { unfold Lm. clear -HL rho0. induction HL; constructor; auto.
    eapply (mrel_map_2 (fun a b => 0 <= a /\ boundedE w b (cst a))); [|eauto].
    intros a' b' [A _]. unfold Rs, cst; simpl. repeat split; lra. }
  assert (Ly : trel (Rs rho) (cvec (S d) (Maj M rho 0)) (cvec (S d) (Maj M 1 0))).
  { apply cvec_trel. unfold Rs; simpl; repeat split; lra. }
  (* scaling: the radius of X is at most rho times the one of X1, and the rounding part *)
  assert (SX : Rs rho X X1).
  { apply (eval_poly_rel (Rs rho)); auto; [|unfold Rs; simpl; repeat split; lra].
    apply (taylor_coeffs_rel (Rs rho)); auto. }
  assert (SU : Rs rho X (eval_poly (taylor_coeffs Lm (cvec (S d) (Maj M 1 0))) (Maj 1 0 0))).
  { apply (eval_poly_rel (Rs rho)); auto; [apply (taylor_coeffs_rel (Rs rho)); auto|].
    unfold Rs; simpl; repeat split; try lra.
    unfold h, QArith_base.Qle; simpl. rewrite Z.shiftl_1_l. assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia). lia. }
  (* the center bound of X1 and the center plus radius bound are the Taylor polynomials on Q *)
  assert (C : Rc X1 (taylor_at M)).
  { destruct Rc_ops as [C0 [C1 [Ca [Cm CQ]]]].
    apply (eval_poly_rel Rc); auto; [|reflexivity].
    apply (taylor_coeffs_rel Rc); auto; [|apply cvec_trel; reflexivity].
    unfold Lm. clear -HL. induction HL; constructor; auto.
    eapply (mrel_map_l (fun a b => 0 <= a /\ boundedE w b (cst a))); [|eauto]. intros; reflexivity. }
  assert (CR : Rcr X1 (taylor_at (M + 1))).
  { destruct Rcr_ops as [C0 [C1 [Ca [Cm CQ]]]].
    apply (eval_poly_rel Rcr); auto; [|unfold Rcr; cbn [mc mr]; ring].
    apply (taylor_coeffs_rel Rcr); auto; [|apply cvec_trel; reflexivity].
    unfold Lm. clear -HL. induction HL; constructor; auto.
    eapply (mrel_map_l (fun a b => 0 <= a /\ boundedE w b (cst a))); [|eauto]. intros; unfold Rcr, cst; simpl; ring. }
  unfold Rc, Rcr in C, CR. destruct BX as [_ [_ [_ BX]]]. destruct SX as [_ [_ [_ [_ [_ [SX _]]]]]].
  destruct SU as [_ [_ [_ [_ [_ [_ SU]]]]]]. fold taylor_round in SU. pose proof (p_ge1 w w0).
  assert (E : Qeq (mr X1) (taylor_at (M + 1) - taylor_at M)) by (rewrite <- C, <- CR; ring).
  rewrite <- E. nra.
Qed.

Lemma taylor_round_nonneg : 0 <= taylor_round.
Proof.
  destruct (Rs_ops 1 ltac:(lra) ltac:(lra)) as [S0 [S1 [Sa [Sm SQ]]]].
  assert (Lr : Forall2 (mrel (Rs 1) (S d)) Lm Lm).
  { unfold Lm. clear -HL. induction HL; constructor; auto.
    eapply (mrel_map_2 (fun a b => 0 <= a /\ boundedE w b (cst a))); [|eauto].
    intros a' b' [A _]. unfold Rs, cst; simpl. repeat split; lra. }
  assert (R : Rs 1 (eval_poly (taylor_coeffs Lm (cvec (S d) (Maj M 1 0))) (Maj 1 0 0))
                   (eval_poly (taylor_coeffs Lm (cvec (S d) (Maj M 1 0))) (Maj 1 0 0))).
  { apply (eval_poly_rel (Rs 1)); auto; try (unfold Rs; simpl; repeat split; lra).
    apply (taylor_coeffs_rel (Rs 1)); auto. apply cvec_trel. unfold Rs; simpl; repeat split; lra. }
  apply R.
Qed.
End TaylorRadius.

(* relations preserved by the operations are preserved by poly_M *)
Section PolyM.
Context {X Y : Type} `{FX : RawFieldOps (A := X)} `{FY : RawFieldOps (A := Y)}.
Variable R : X -> Y -> Prop.
Hypotheses (R0 : R zero zero) (R1 : R one one)
  (Radd : forall a b a' b', R a b -> R a' b' -> R (add a a') (add b b'))
  (Rmul : forall a b a' b', R a b -> R a' b' -> R (mul a a') (mul b b'))
  (Rabs : forall a b, R a b -> R (abs a) (abs b))
  (Rmax : forall a b a' b', R a b -> R a' b' -> R (max a a') (max b b')).

Lemma poly_M_rel d rho rho' (p : @tuple (S d) (@mpoly X (S d))) q y z : R rho rho' ->
  trel (mrel R (S d)) p q -> trel R y z -> R (poly_M rho p y) (poly_M rho' q z).
Proof.
  intros Hr Hp Hy. unfold poly_M, poly_M_with. apply Rmax; auto.
  apply (poly_vec_bound_with_rel R R abs abs); auto.
  apply (shift_mpoly_rel R R0 R1 Radd Rmul); auto.
Qed.
End PolyM.

(* the same for poly_M_with with the norms n1, n2 and a relation U of the norm values *)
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
    apply (poly_M_rel Rq); auto. }
  assert (two : Rq 2 (embNat 2)) by (unfold Rq; reflexivity).
  apply (Qle_of (R := ConstructiveRcomplete.CRealConstructive)). rewrite <- abs_inject_Q, inject_Q_minus, archimedean.Qmult, archimedean.Qmult.
  unfold Rq in Ev, Er, two. rewrite <- Ev, <- Er, <- two.
  apply taylor_near; auto.
  - rewrite <- Q0. apply archimedean.Qle. exact h0.
  - rewrite Er, two, <- archimedean.Qmult, <- archimedean.Qmult, <- Q1. apply archimedean.Qle. exact Hq.
Qed.
End TaylorQ.


Lemma mrel_map_r {X Y Z} (R : X -> Y -> Prop) (S : X -> Z -> Prop) (g : Y -> Z) n p q :
  (forall a b, R a b -> S a (g b)) -> mrel R n p q -> mrel S n p (mpoly_map g q).
Proof. intros G. revert p q. induction n; simpl; [eauto|]. intros p q F. induction F; constructor; eauto. Qed.

Lemma Rs_max rho a b a' b' : 0 <= rho -> Rs rho a b -> Rs rho a' b' -> Rs rho (max a a') (max b b').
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
   subadditive and submultiplicative, and the balls of coefficients are bounded by it *)
Class CoeffNorm (C : Type) := c_norm : C -> Q.

Class CoeffNormSound (C : Type) `{RawRingWithOpp (A := C)} (Bt : Type) `{BallSize Bt} `{CoeffBall C Bt} `{CoeffNorm C} := {
  c_norm_nonneg c : 0 <= c_norm c;
  c_norm0 : c_norm (zero : C) <= 0;
  c_norm1 : c_norm (one : C) <= 1;
  c_norm_add (a b : C) : c_norm (add a b) <= c_norm a + c_norm b;
  c_norm_mul (a b : C) : c_norm (mul a b) <= c_norm a * c_norm b;
  c_ball_bounded w : (0 <= w)%Z -> forall c, boundedE w (c_ball w c) (Maj (c_norm c) 0 1) }.

#[global] Instance real_coeff_norm : CoeffNorm Qr := fun c => Qabs (qr c).

#[global] Instance real_coeff_norm_sound : CoeffNormSound Qr ball.
Proof.
  constructor; cbv [c_norm real_coeff_norm].
  - intros c. apply Qabs_nonneg.
  - unfold QArith_base.Qle; simpl; lia.
  - unfold QArith_base.Qle; simpl; lia.
  - intros a b. cbn [qr add Qr_rawRing]. rewrite Qred_correct. apply Qabs_triangle.
  - intros a b. cbn [qr mul Qr_rawRing]. rewrite Qred_correct, Qabs_Qmult. apply Qle_refl.
  - intros w w0 c. apply bounded_of_Q; auto. apply Qle_refl.
Qed.

Section Coefficients.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} {Bt : Type} `{BB : BallBounds Bt}
  `{CB : !CoeffBall C Bt} `{CN : !CoeffNorm C} `{CNS : !CoeffNormSound C Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} (rhs : @tuple (S d) (PolyExpr C)).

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

Definition Rb w (a : Q) (b : Bt) := 0 <= a /\ boundedE w b (cst a).

Lemma RA_Rb w (w0 : (0 <= w)%Z) q a : RA q a -> Rb w a (c_ball w q).
Proof.
  unfold RA, Rb. intros Hq. split; [eapply Qle_trans; [apply c_norm_nonneg|exact Hq]|].
  apply (boundedE_weaken w w0 _ _ _ (c_ball_bounded w w0 q)); cbn [mc mr mu cst]; lra.
Qed.

Lemma rhs_bounded w (w0 : (0 <= w)%Z) : trel (mrel (Rb w) (S d)) fabs (ball_rhs w d rhs).
Proof.
  intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly C (S d))) by auto.
  apply (mrel_map RA); [apply RA_Rb; auto|]. apply rhs_RA; auto.
Qed.

Lemma Fis_bounded {Nmax} (F : @tuple (S d) (list (@mpoly C (S d)))) w (w0 : (0 <= w)%Z) N i :
  F = taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax -> (N <= Nmax)%nat -> (i < S d)%nat ->
  let l := tuple_nth i (ball_Fis w d F) nil in
  Forall2 (mrel (Rb w) (S d)) (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) (skipn (length l - S N) l).
Proof.
  intros -> HN Hi l. unfold l, ball_Fis, taylor_lists.
  rewrite (tuple_map_nth _ _ _ _ (nil : list (@mpoly C (S d)))) by auto.
  destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ zero), T by auto.
  rewrite length_map, taylor_list_length. replace (S Nmax - S N)%nat with (Nmax - N)%nat by lia. rewrite skipn_map.
  rewrite <- (taylor_list_skipn (poly_lie_deriv fabs) (poly_comp1 i) Nmax N HN).
  apply (Forall2_mrel_map RA); [apply RA_Rb; auto|].
  apply Forall2_skipn. destruct RA_ops as [R0 [R1 [Ra Rm]]].
  apply (lie_taylor_list_rel RA R0 R1 Ra Rm d _ _ Nmax i rhs_RA).
Qed.

(* the bound for the weight exponent (ballstep.v) of balls with centers <= M, radii <= 1 *)
Definition kmax (M : Q) : nat := Z.to_nat (Z.log2_up (Qceiling (M + 1))).

(* the bound for the step bound radius (ballstep.v) of balls with centers <= M, radii <= 1 *)
Definition radius_max (M : Q) : Q :=
  let P := poly_M (Maj (qpow 2 (kmax M)) 0 0) (tuple_map (mpoly_map cst) fabs) (cvec (S d) (Maj M 1 0)) in
  4 * (mc P + mr P + 2 * mu P).

Section RadiusBound.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
#[local] Instance rb_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance rb_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance rb_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Instance rb_bt_ring : @RawRing Bt _ := bt_rawRing w.

Lemma weight_le (y : @tuple (S d) Bt) M rho : 0 <= M -> rho <= 1 ->
  (forall i, (i < S d)%nat -> boundedE w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  (weight_exp w y <= kmax M)%nat.
Proof.
  intros M0 r1 Hy. unfold weight_exp, kmax.
  set (L := Z.log2_up (Qceiling (M + 1))).
  assert (L0 : (0 <= L)%Z) by apply Z.log2_up_nonneg.
  assert (c1 : (1 <= Qceiling (M + 1))%Z).
  { rewrite Zle_Qle. pose proof (Qle_ceiling (M + 1)). change (inject_Z 1) with 1. lra. }
  assert (CL : M + 1 <= inject_Z (2 ^ L)).
  { apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle.
    apply (proj2 (Z.log2_up_le_pow2 (Qceiling (M + 1)) L ltac:(lia))). unfold L. lia. }
  pose proof (p_ge1 w w0) as P1.
  match goal with |- (Z.to_nat (Z.log2 ?X - w) <= _)%nat => assert (F : (X <= 2 ^ (w + L))%Z); [|set (FX := X) in *] end.
  { assert (Hl : forall i, In i (seq 0 (S d)) -> (i < S d)%nat) by (intros i I; apply in_seq in I; lia).
    induction (seq 0 (S d)) as [|i l IH]; simpl; [apply Z.pow_nonneg; lia|].
    apply Z.max_lub; [apply IH; intros; apply Hl; simpl; auto|].
    destruct (bE_norm w _ _ (Hy i (Hl i (or_introl eq_refl)))) as [_ [_ [Hm He]]]. cbn [mc mr mu] in Hm, He.
    set (P := inject_Z (Z.shiftl 1 w)) in *.
    assert (EP : Qeq (inject_Z (2 ^ (w + L))) (P * inject_Z (2 ^ L))) by (unfold P; rewrite Z.shiftl_1_l, Z.pow_add_r, inject_Z_mult by lia; reflexivity).
    rewrite Zle_Qle, inject_Z_plus, EP. nra. }
  assert (Lg : (Z.log2 FX <= w + L)%Z).
  { rewrite <- (Z.log2_pow2 (w + L)) by lia. apply Z.log2_le_mono. exact F. }
  lia.
Qed.

Lemma bounded_bpow2 k : bounded w (bpow2 w k) (Maj (qpow 2 k) 0 0).
Proof.
  assert (K : (0 <= 2 ^ Z.of_nat k)%Z) by (apply Z.pow_nonneg; lia).
  assert (W : (0 <= 2 ^ w)%Z) by (apply Z.pow_nonneg; lia).
  unfold bounded, bpow2. cbn [m e mc mr mu]. rewrite qpow2, !Z.shiftl_1_l, Z.pow_add_r by lia.
  rewrite Z.abs_eq by lia. rewrite inject_Z_mult.
  assert (0 <= inject_Z (2 ^ Z.of_nat k)) by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
  assert (0 <= inject_Z (2 ^ w)) by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
  change (inject_Z 0) with 0. repeat split; try lra; lia.
Qed.

Lemma radius_bounded (y : @tuple (S d) Bt) M rho : 0 <= M -> 0 <= rho -> rho <= 1 ->
  (forall i, (i < S d)%nat -> boundedE w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  0 <= radius w (weight_exp w y) (ball_rhs w d rhs) y <= radius_max M.
Proof.
  intros M0 r0 r1 Hy.
  set (k := weight_exp w y). assert (Kk : (k <= kmax M)%nat) by (apply (weight_le y M rho); auto).
  set (G := qpow 2 (kmax M)).
  assert (G0 : 0 <= G) by (unfold G; rewrite qpow2; change 0 with (inject_Z 0); rewrite <- Zle_Qle; apply Z.pow_nonneg; lia).
  assert (Bk : bounded w (bpow2 w k) (Maj G 0 0)).
  { apply (bounded_weaken _ w0 _ _ _ (bounded_bpow2 k)); cbn [mc mr mu]; try lra.
    unfold G. rewrite !qpow2, <- Zle_Qle. apply Z.pow_le_mono_r; lia. }
  assert (Hp : trel (mrel (boundedE w) (S d)) (ball_rhs w d rhs) (tuple_map (mpoly_map cst) fabs)).
  { intros i Hi a b. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
    apply (mrel_map (Rb w)); [intros ? ? [_ Hb]; exact Hb|]. apply (rhs_bounded w w0 i Hi zero a). }
  assert (B : bounded w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y) (poly_M (Maj G 0 0) (tuple_map (mpoly_map cst) fabs) (cvec (S d) (Maj M rho 0)))).
  { apply (poly_M_with_rel (boundedE w) (bounded w)); auto.
    - apply bE_zero.
    - apply bE_one; auto.
    - intros; apply bE_add; auto.
    - intros; apply bE_mul; auto.
    - intros; apply bE_norm; auto.
    - apply bounded_zero.
    - intros; apply bounded_add; auto.
    - intros; apply bounded_mul; auto.
    - intros; apply bounded_max; auto.
    - intros i Hi a b. rewrite (tuple_nth_indep y i a (bt_zero w)), cvec_nth by auto. apply Hy; auto. }
  destruct (Rs_ops 1 ltac:(lra) ltac:(lra)) as [S0 [S1 [Sa [Sm _]]]].
  assert (Sc : Rs 1 (poly_M (Maj G 0 0) (tuple_map (mpoly_map cst) fabs) (cvec (S d) (Maj M rho 0)))
                    (poly_M (Maj G 0 0) (tuple_map (mpoly_map cst) fabs) (cvec (S d) (Maj M 1 0)))).
  { apply (poly_M_rel (Rs 1)); auto.
    - intros a b a' b' Ha Ha'; exact (Rs_max 1 a b a' b' ltac:(lra) Ha Ha').
    - unfold Rs; cbn [mc mr mu]; repeat split; lra.
    - intros i Hi a b. rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
      rewrite (tuple_map_nth _ _ _ _ (zero : @mpoly Q (S d))) by auto.
      apply (mrel_map_2 (fun a b => Rb w a b) _ _ _ _ _ (tuple_nth i (ball_rhs w d rhs) zero)); [|apply rhs_bounded; auto].
      intros a' b' [A _]. unfold Rs, cst; simpl; repeat split; lra.
    - apply cvec_trel. unfold Rs; simpl; repeat split; lra. }
  unfold radius, radius_max. cbv zeta.
  fold G. set (P := poly_M (Maj G 0 0) (tuple_map (mpoly_map cst) fabs) (cvec (S d) (Maj M 1 0))) in *.
  pose proof (sup_bounded w w0 _ _ B) as U. destruct Sc as [? [? [? [? [? [? ?]]]]]].
  assert (Sp : 0 <= sup w (poly_M_with (bt_norm w) (bpow2 w k) (ball_rhs w d rhs) y)).
  { destruct B as [_ [Be _]]. unfold sup, QArith_base.Qle. simpl. lia. }
  set (X := poly_M (Maj G 0 0) (tuple_map (mpoly_map cst) fabs) (cvec (S d) (Maj M rho 0))) in *.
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
  (forall i, (i < S d)%nat -> boundedE w (tuple_nth i y (bt_zero w)) (Maj M rho 0)) ->
  2 * ((1 # Z.to_pos (Z.shiftl 1 s)) * rq d fabs M) <= 1 -> 2 * ((1 # Z.to_pos (Z.shiftl 1 s)) * rq d fabs (M + 1)) <= 1 ->
  step w (ball_rhs w d rhs) (ball_Fis w d F) N s y = Some y' ->
  forall i, (i < S d)%nat -> inject_Z (bt_e (tuple_nth i y' (bt_zero w))) <=
    inject_Z (Z.shiftl 1 w) * (rho * (1 + 2 * (1 # Z.to_pos (Z.shiftl 1 s)) * (rq d fabs (M + 1) + rq d fabs M))
      + trunc N (weight_exp w y) (radius w (weight_exp w y) (ball_rhs w d rhs) y) s)
    + taylor_round d (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) M + 2.
Proof.
  intros HF HN M0 r0 r1 Hy HrM HrM1 Es.
  pose proof (radius_bounded y M rho M0 r0 r1 Hy) as [R0 _].
  unfold trunc. set (h := 1 # Z.to_pos (Z.shiftl 1 s)) in *.
  change (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) with h.
  set (q := radius w (weight_exp w y) (ball_rhs w d rhs) y * h) in *.
  set (k := weight_exp w y) in *.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  assert (q0 : 0 <= q) by (unfold q; apply Qmult_le_0_compat; auto).
  unfold step in Es. cbv zeta in Es. fold k h q in Es.
  destruct (Qle_bool q (1 # 4) && Z.leb 0 s && Z.leb s w)%bool eqn:Cq; [|discriminate].
  rewrite !andb_true_iff, !Z.leb_le in Cq. destruct Cq as [[_ C0] Cw].
  revert Es. destruct (seq_to_tuple _ _) as [t T]. cbn [proj1_sig]. intros Es. injection Es as <-.
  intros i Hi. rewrite T by auto. rewrite (proj2 (bE_widen _ _ _)).
  (* the radius of the Taylor polynomial on balls, and its values on Q at M and M + 1 *)
  pose proof (taylor_radius w w0 d _ _ (Fis_bounded F w w0 N i HF ltac:(lia) Hi) y M rho s M0 r0 r1 ltac:(lia) ltac:(lia) Hy) as TR.
  unfold taylor_ball in TR.
  pose proof (taylor_Q_near d fabs N i M h Hi h0 HrM) as QM.
  pose proof (taylor_Q_near d fabs N i (M + 1) h Hi h0 HrM1) as QM1.
  unfold taylor_at in TR. fold h in TR. apply Qabs_Qle_condition in QM, QM1.
  set (a := eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) (cvec (S d) M)) h) in *.
  set (b := eval_poly (taylor_coeffs (taylor_list (poly_lie_deriv fabs) (poly_comp1 i) N) (cvec (S d) (M + 1))) h) in *.
  set (E := taylor_value_with _ _ _ _ _) in TR |- *.
  set (P := inject_Z (Z.shiftl 1 w)) in *. pose proof (p_ge1 w w0) as P1. fold P in P1.
  (* ulps x <= x 2^w + 1 *)
  pose proof (Qceiling_lt (qpow 2 k * (2 * qpow q (S N)) * P)) as U. unfold ulps. fold P.
  rewrite inject_Z_plus, inject_Z_plus. unfold Zminus in U. rewrite inject_Z_plus, inject_Z_opp in U.
  change (inject_Z 1) with 1 in *.
  set (u := inject_Z (Qceiling (qpow 2 k * (2 * qpow q (S N)) * P))) in *.
  set (rr := 2 * h * (rq d fabs (M + 1) + rq d fabs M)) in *.
  assert (Hd : rho * (b - a) <= rho * (1 + rr)) by (unfold rr; nra).
  assert (P * (rho * (b - a)) <= P * (rho * (1 + rr))) by nra.
  set (tq := qpow 2 k * (2 * qpow q (S N))) in *.
  assert (Qeq (P * (rho * (1 + rr) + tq)) (P * (rho * (1 + rr)) + tq * P)) by ring.
  nra.
Qed.
End RadiusBound.
End Coefficients.

(* the factor 1 + x of one step is undone by (1 - x/n)^n, which bounds the product of the
   factors of all steps by 2^n while the sum of the x is at most n/2 *)
Section Growth.
Lemma bernoulli x n : 0 <= x -> 1 + inject_Z (Z.of_nat n) * x <= qpow (1 + x) n.
Proof.
  intros X. induction n; [change (1 + 0 * x <= 1); lra|]. change (qpow (1 + x) (S n)) with ((1 + x) * qpow (1 + x) n).
  rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. assert (0 <= inject_Z (Z.of_nat n)) by (unfold QArith_base.Qle; simpl; lia).
  change (inject_Z 1) with 1. nra.
Qed.

Lemma growth x n : (1 <= n)%nat -> 0 <= x -> x <= inject_Z (Z.of_nat n) ->
  (1 + x) * qpow (1 - x / inject_Z (Z.of_nat n)) n <= 1.
Proof.
  intros N X Xn. set (z := inject_Z (Z.of_nat n)) in *.
  assert (Z1 : 1 <= z) by (unfold z, QArith_base.Qle; simpl; lia).
  set (y := x / z). assert (Ex : Qeq x (z * y)) by (unfold y; field; intros E; rewrite E in Z1; lra).
  assert (0 <= y /\ y <= 1) as [Y0 Y1].
  { split; apply (Qmult_le_l _ _ z); lra || (rewrite <- Ex; lra). }
  pose proof (bernoulli y n Y0) as Bn. fold z in Bn.
  pose proof (qpow_le1 ((1 + y) * (1 - y)) n ltac:(nra) ltac:(nra)) as P1. rewrite qpow_mul in P1.
  pose proof (qpow_nonneg (1 - y) n ltac:(lra)).
  rewrite Ex. nra.
Qed.
End Growth.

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
   |x| plus the radius; the start balls have radius <= 4 2^-w *)
Section SizeSound.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)} `{BZ : !BallSize Bt} `{BA : !BallApprox E Bt}.

Class SizeSound := {
  inbE_size w x b : (0 <= w)%Z -> inbE w x b -> (0 <= bt_e b)%Z /\
    CRle CR (inject_Q (bt_m b # Z.to_pos (Z.shiftl 1 w))) (add (norm x) (inject_Q (bt_e b # Z.to_pos (Z.shiftl 1 w))));
  bt_of_e w x : (0 <= w)%Z -> (bt_e (bt_of w x) <= 4)%Z }.
End SizeSound.

Section RealSize.
Add Ring BRRing: (ComRingTheory (A := BR)).
#[global] Instance real_size_sound : SizeSound (CR := BRealConstructive) (E := BR) (Bt := ball).
Proof.
  constructor.
  - intros w x b w0 [He Hz]. split; [exact He|]. unfold near in Hz.
    set (c := m b # _) in *. set (r := e b # _) in *.
    change (bt_m b) with (Z.abs (m b)). change (bt_e b) with (e b). fold r.
    change (Z.abs (m b) # Z.to_pos (Z.shiftl 1 w)) with (Qabs c).
    rewrite <- abs_inject_Q. change (norm x) with (abs x).
    assert (Ex : (inject_Q c : BR) == add x (opp (minus x (inject_Q c)))) by ring.
    rewrite Ex. apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp.
    apply le_le_plus_le; [apply le_refl|exact Hz].
  - intros w x w0. cbv [bt_of real_approx bt_e real_ball_size]. apply bs_e.
Qed.
End RealSize.

(* if the solution Y is bounded by B on [0, T], then the centers of the balls after
   steps of total time <= T are bounded by B plus their radius (radii are >= 0) *)
Section Center.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)} `{BZ : !BallSize Bt} `{BA : !BallApprox E Bt}
  `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{SS : !SizeSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

Lemma encl_DE w (w0 : (0 <= w)%Z) :
  encl (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) Nmax w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)).
Proof. rewrite (Fis_ok D). apply enclosure_data; auto. Qed.

Lemma y0_inbE w (w0 : (0 <= w)%Z) : trel (inbE w) (start D) (ball_y0 D w).
Proof.
  intros i Hi a b. unfold ball_y0.
  rewrite (tuple_map_nth _ _ _ _ a) by auto. apply bt_of_inb, w0.
Qed.

Lemma end_center (Y : CRcarrier CR -> @tuple (S d) E) (T B : Q) w pre yb : (0 <= w)%Z ->
  ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  (forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat -> CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B)) ->
  time pre <= T -> brun D w (order Nmax w) pre = Some yb ->
  forall i, (i < S d)%nat -> (0 <= bt_e (tuple_nth i yb (bt_zero w)))%Z /\
  (bt_m (tuple_nth i yb (bt_zero w)) # Z.to_pos (Z.shiftl 1 w)) <= B + (bt_e (tuple_nth i yb (bt_zero w)) # Z.to_pos (Z.shiftl 1 w)).
Proof.
  intros w0 [Y0 DY] HB HT E' i Hi.
  (* the solution at time pre lies in the ball *)
  assert (Yb : inbE w (tuple_nth i (Y (inject_Q (time pre))) zero) (tuple_nth i yb (bt_zero w))).
  { destruct pre as [|s pre'].
    - unfold brun in E'. cbn [run] in E'. injection E' as <-. change (time nil) with 0%Q.
      refine (inbE_proper w _ _ _ _ (y0_inbE w w0 i Hi zero (bt_zero w))).
      apply tuple_nth_proper; [symmetry; exact Y0|reflexivity].
    - assert (Hr : run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)) (order Nmax w) (s :: pre') (ball_y0 D w) <> None)
        by (unfold brun in E'; rewrite E'; discriminate).
      destruct (ball_run_correct (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) Nmax w w0 _ _ (order Nmax w) (order_le _ _) (encl_DE w w0)
                  (s :: pre') (start D) (ball_y0 D w) (y0_inbE w w0) Hr ltac:(simpl; lia)) as [Y' [[[[_ _] Sb] _] U]].
      pose proof (Sb (length (s :: pre')) w _ _ (order Nmax w) (ball_y0 D w) yb w0 (order_le _ _) (encl_DE w w0) (le_n _) (y0_inbE w w0)
                    ltac:(rewrite firstn_all; exact E') i Hi zero (bt_zero w)) as X.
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

(* L = log2_up (ceil (4 (r + 1))) satisfies 4 (r + 1) <= 2^L <= 8 r + 10 *)
Lemma step_exp r : 0 <= r -> let L := Z.log2_up (Qceiling (4 * (r + 1))) in
  (0 <= L)%Z /\ 4 * (r + 1) <= inject_Z (Z.shiftl 1 L) /\ inject_Z (Z.shiftl 1 L) <= 8 * r + 10.
Proof.
  intros R L. pose proof (Qle_ceiling (4 * (r + 1))) as C1. pose proof (Qceiling_lt (4 * (r + 1))) as C2.
  set (X := Qceiling (4 * (r + 1))) in *.
  assert (X1 : (1 < X)%Z) by (assert (H : inject_Z 1 < inject_Z X) by (change (inject_Z 1) with 1; lra); rewrite <- Zlt_Qlt in H; exact H).
  destruct (Z.log2_up_spec X X1) as [S1 S2]. fold L in S1, S2.
  assert (L1 : (0 < L)%Z) by (apply Z.log2_up_pos; lia).
  assert (E : (2 ^ L = 2 * 2 ^ (Z.pred L))%Z) by (rewrite <- Z.pow_succ_r, Z.succ_pred by lia; reflexivity).
  rewrite Z.shiftl_1_l. split; [lia|split].
  - apply (Qle_trans _ (inject_Z X)); auto. rewrite <- Zle_Qle. auto.
  - unfold Zminus in C2. rewrite inject_Z_plus in C2. change (inject_Z (- (1))) with (-1) in C2.
    apply (Qle_trans _ (2 * inject_Z X)); [|lra]. change 2 with (inject_Z 2). rewrite <- inject_Z_mult, <- Zle_Qle. lia.
Qed.

Lemma time_snoc pre s : Qeq (time (pre ++ cons s nil)) (time pre + (1 # Z.to_pos (Z.shiftl 1 s))).
Proof. unfold time. rewrite !Qred_correct, fold_left_app. reflexivity. Qed.

Lemma rq_nonneg {d} f x : 0 <= rq d f x.
Proof.
  unfold rq, poly_M, poly_M_with. simpl max.
  match goal with |- context [Qmax 1 ?t] => pose proof (Q.le_max_l 1 t); set (u := Qmax 1 t) in * end.
  apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; [discriminate|apply (Qle_trans _ 1); [discriminate|assumption]|discriminate].
Qed.

Lemma sum_ge {X} (f : X -> Q) l x : (forall y, In y l -> 0 <= f y) -> In x l -> f x <= fold_right QArith_base.Qplus 0 (map f l).
Proof.
  induction l as [|y l IH]; intros F I; [destruct I|]. simpl.
  assert (0 <= fold_right QArith_base.Qplus 0 (map f l)).
  { clear IH I. induction l as [|z l IHl]; simpl; [lra|]. pose proof (F z (or_intror (or_introl eq_refl))).
    assert (0 <= fold_right QArith_base.Qplus 0 (map f l)) by (apply IHl; intros u [<-|U]; apply F; simpl; auto). lra. }
  pose proof (F y (or_introl eq_refl)).
  destruct I as [<-|I]; [lra|]. specialize (IH (fun u U => F u (or_intror U)) I). lra.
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

(* steps of size >= 2^-S take time >= length 2^-S *)
Lemma time_lower S l : (forall s, In s l -> (0 <= s <= S)%Z) ->
  inject_Z (Z.of_nat (length l)) * (1 # Z.to_pos (Z.shiftl 1 S)) <= time l.
Proof.
  intros H. unfold time. rewrite Qred_correct.
  assert (G : forall l q, (forall s, In s l -> (0 <= s <= S)%Z) ->
    q + inject_Z (Z.of_nat (length l)) * (1 # Z.to_pos (Z.shiftl 1 S)) <= fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s))) l q).
  { clear l H. induction l as [|x l IH]; intros q Hl; cbn [length fold_left].
    - change (inject_Z (Z.of_nat 0)) with 0. lra.
    - eapply Qle_trans; [|apply IH; intros; apply Hl; simpl; auto].
      destruct (Hl x (or_introl eq_refl)) as [X0 XS].
      assert (hx : 1 # Z.to_pos (Z.shiftl 1 S) <= 1 # Z.to_pos (Z.shiftl 1 x)).
      { unfold QArith_base.Qle. cbn [Qnum Qden]. rewrite !Z.mul_1_l, !Z2Pos.id, !Z.shiftl_1_l
          by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia). apply Z.pow_le_mono_r; lia. }
      rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. change (inject_Z 1) with 1. lra. }
  specialize (G l 0 H). lra.
Qed.

(* shrink finds a step size when all s' >= S1 are small enough *)
Lemma shrink_spec g N k r S1 : forall n s,
  (forall s', (s <= s')%Z -> (S1 <= s')%Z -> trunc N k r s' <= 1 # Z.to_pos (Z.shiftl 1 (s' + g))) ->
  (S1 - s <= Z.of_nat n)%Z ->
  (s <= shrink g N k r s n <= Z.max s S1)%Z /\
  trunc N k r (shrink g N k r s n) <= 1 # Z.to_pos (Z.shiftl 1 (shrink g N k r s n + g)).
Proof.
  induction n as [|n IH]; intros s H L; cbn [shrink].
  - split; [lia|]. apply H; lia.
  - destruct (Qle_bool (trunc N k r s) _) eqn:C.
    + split; [lia|]. apply Qle_bool_iff. exact C.
    + assert (Ls : (s < S1)%Z).
      { destruct (Z.lt_ge_cases s S1) as [?|G]; auto.
        rewrite (proj2 (Qle_bool_iff _ _) (H s (Z.le_refl s) G)) in C. discriminate. }
      destruct (IH (s + 1)%Z) as [B1 B2]; [intros; apply H; lia|lia|]. split; [lia|exact B2].
Qed.

Section Reach.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)} `{BZ : !BallSize Bt} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{SS : !SizeSound (CR := CR) (E := Ev) (Bt := Bt)} `{BB : !BallBounds Bt}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound Cf Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).
Hypothesis HN : (1 <= Nmax)%nat.
Variables (Y : CRcarrier CR -> @tuple (S d) Ev) (T B : Q).
Hypothesis HY : ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y.
Hypothesis HB : forall t, in_interval (inject_Q 0) (inject_Q T) t -> forall i, (i <= d)%nat ->
  CRle CR (norm (tuple_nth i (Y t) zero)) (inject_Q B).

(* bound for the centers, for the step radius r, the growth rate a of the radii, the
   rounding error c per step, the error K per time, the number n of factors, and the
   exponent bounds of the step sizes *)
Let M := Qabs B + 1.
Let Rm := radius_max (ivp_rhs ivp) M.
Let a := 2 * (rq d (fabs (ivp_rhs ivp)) (M + 1) + rq d (fabs (ivp_rhs ivp)) M).
Let round N := fold_right QArith_base.Qplus 0 (map (fun i => taylor_round d (taylor_list (poly_lie_deriv (fabs (ivp_rhs ivp))) (poly_comp1 i) N) M) (seq 0 (S d))).
Let c := fold_right QArith_base.Qplus 0 (map round (seq 0 (S Nmax))) + 2.
Let K := 1 + c.
Let n := S (Z.to_nat (Qceiling (2 * a * (Qabs T + 1)))).
Let G := qpow 2 (kmax M).
Let LM := Z.log2_up (Qceiling (4 * (Rm + 1))).
Let Ls := Z.log2_up (Qceiling (2 * G * (Rm * Rm) + 1)).
Let Lx := Z.max LM Ls.

Lemma Rm_nonneg : 0 <= Rm.
Proof.
  assert (M0 : 0 <= M) by (unfold M; pose proof (Qabs_nonneg B); lra).
  assert (Hz : forall i, (i < S d)%nat -> boundedE 0 (tuple_nth i (cvec (S d) (bt_zero 0)) (bt_zero 0)) (Maj M 0 0)).
  { intros i Hi. rewrite cvec_nth by auto. apply (boundedE_weaken _ (Z.le_refl 0) _ _ _ (bE_zero 0)); simpl; lra. }
  destruct (radius_bounded (ivp_rhs ivp) 0 (Z.le_refl 0) (cvec (S d) (bt_zero 0)) M 0 M0 (Qle_refl 0) ltac:(lra) Hz). unfold Rm. lra.
Qed.

Lemma G_nonneg : 0 <= G.
Proof. unfold G. rewrite qpow2. change 0 with (inject_Z 0). rewrite <- Zle_Qle. apply Z.pow_nonneg. lia. Qed.

Lemma Lx_nonneg : (0 <= Lx)%Z.
Proof. unfold Lx, LM. pose proof (Z.log2_up_nonneg (Qceiling (4 * (Rm + 1)))). lia. Qed.

Lemma q_pow q N : (1 <= N)%nat -> 0 <= q -> q <= 1 # 4 -> qpow q (S N) <= q * q.
Proof.
  intros N1 q0 q4. destruct N as [|N]; [lia|]. change (qpow q (S (S N))) with (q * (q * qpow q N)).
  assert (qpow q N <= 1).
  { clear N1. induction N; [simpl; lra|]. change (qpow q (S N)) with (q * qpow q N).
    pose proof (qpow_nonneg q N q0). nra. }
  pose proof (qpow_nonneg q N q0). nra.
Qed.

(* the truncation error of steps 2^-s with s >= g + Lx is small enough *)
Lemma trunc_small N k r s g : (1 <= N)%nat -> 0 <= r -> r <= Rm -> (k <= kmax M)%nat -> (0 <= g)%Z -> (g + Lx <= s)%Z ->
  trunc N k r s <= 1 # Z.to_pos (Z.shiftl 1 (s + g)).
Proof.
  intros N1 r0 rR Kk g0 Hs. pose proof Rm_nonneg as Rm0. pose proof G_nonneg as G0. pose proof Lx_nonneg as Lx0.
  destruct (step_exp Rm Rm0) as [LM0 [LM1 _]]. fold LM in LM0, LM1.
  assert (Ls0 : (0 <= Ls)%Z) by apply Z.log2_up_nonneg.
  assert (Ls1 : 2 * G * (Rm * Rm) + 1 <= e2 Ls).
  { apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle, Z.shiftl_1_l.
    assert (0 < Qceiling (2 * G * (Rm * Rm) + 1))%Z.
    { assert (H1 : inject_Z 0 < inject_Z (Qceiling (2 * G * (Rm * Rm) + 1))).
      { apply (Qlt_le_trans _ (2 * G * (Rm * Rm) + 1)); [|apply Qle_ceiling].
        change (inject_Z 0) with 0. assert (0 <= Rm * Rm) by nra. nra. }
      rewrite <- Zlt_Qlt in H1. exact H1. }
    apply (proj2 (Z.log2_up_le_pow2 (Qceiling (2 * G * (Rm * Rm) + 1)) Ls ltac:(lia))). unfold Ls. lia. }
  assert (Gk : 0 <= qpow 2 k <= G).
  { unfold G. rewrite !qpow2. change 0 with (inject_Z 0). rewrite <- !Zle_Qle.
    split; [apply Z.pow_nonneg; lia|apply Z.pow_le_mono_r; lia]. }
  assert (S0 : (0 <= s)%Z) by lia.
  assert (EsLM : e2 LM <= e2 s) by (apply e2_mono; unfold Lx in Hs; lia).
  assert (Esg : e2 Ls * e2 g <= e2 s) by (rewrite <- shiftl_add by lia; apply e2_mono; unfold Lx in Hs; lia).
  pose proof (e2_pos g g0) as Eg. pose proof (e2_pos s S0) as Es0.
  unfold trunc. change (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) with (1 # Z.to_pos (Z.shiftl 1 s)).
  set (h := 1 # Z.to_pos (Z.shiftl 1 s)). pose proof (h_e2 s S0) as hs. fold h in hs.
  assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
  set (q := r * h).
  assert (qs : Qeq (q * e2 s) r) by (unfold q; rewrite <- Qmult_assoc, hs; ring).
  assert (q0 : 0 <= q) by (unfold q; nra).
  assert (q4 : q <= 1 # 4).
  { apply (Qmult_le_r _ _ (e2 s) Es0). rewrite qs. lra. }
  pose proof (q_pow q N N1 q0 q4) as Qp. pose proof (qpow_nonneg q (S N) q0).
  apply inv_le; [lia|]. rewrite shiftl_add by lia.
  (* 2^k 2 q^(N+1) 2^s 2^g <= 2 G r^2 h 2^g <= h 2^s = 1 *)
  assert (A1 : qpow 2 k * (2 * qpow q (S N)) <= G * (2 * (q * q))) by (apply Qmult_le_compat_nonneg; lra).
  assert (A2 : Qeq (G * (2 * (q * q)) * (e2 s * e2 g)) (2 * G * (r * r) * e2 g * h)).
  { unfold q.
    transitivity (2 * G * (r * r) * e2 g * h * (h * e2 s)); [ring|]. rewrite hs. ring. }
  assert (A3 : 2 * G * (r * r) * e2 g <= e2 s).
  { assert (r * r <= Rm * Rm) by nra. assert (2 * G * (r * r) <= 2 * G * (Rm * Rm)) by nra. nra. }
  assert (A4 : 2 * G * (r * r) * e2 g * h <= 1).
  { assert (2 * G * (r * r) * e2 g * h <= e2 s * h) by (apply Qmult_le_compat_r; lra).
    assert (Qeq (e2 s * h) 1) by (rewrite Qmult_comm; exact hs). lra. }
  assert (0 <= e2 s * e2 g) by nra.
  assert (qpow 2 k * (2 * qpow q (S N)) * (e2 s * e2 g) <= G * (2 * (q * q)) * (e2 s * e2 g)) by (apply Qmult_le_compat_r; lra).
  lra.
Qed.

Lemma M_nonneg : 0 <= M.
Proof. unfold M. pose proof (Qabs_nonneg B). lra. Qed.

Lemma a_nonneg : 0 <= a.
Proof. unfold a. pose proof (rq_nonneg (fabs (ivp_rhs ivp)) M). pose proof (rq_nonneg (fabs (ivp_rhs ivp)) (M + 1)). lra. Qed.

Lemma n_ge1 : 1 <= inject_Z (Z.of_nat n).
Proof. change 1 with (inject_Z 1). rewrite <- Zle_Qle. unfold n. lia. Qed.

Lemma n_a : 2 * a * (Qabs T + 1) <= inject_Z (Z.of_nat n).
Proof. unfold n. apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle. lia. Qed.

Lemma round_nonneg N i : (N <= Nmax)%nat -> (i < S d)%nat -> 0 <= taylor_round d (taylor_list (poly_lie_deriv (fabs (ivp_rhs ivp))) (poly_comp1 i) N) M.
Proof.
  intros HN' Hi.
  exact (taylor_round_nonneg _ _ _ _ (Fis_bounded (ivp_rhs ivp) D.(Fis) 0 (Z.le_refl 0) N i (Fis_ok D) HN' Hi) M M_nonneg).
Qed.

(* c bounds the rounding error per step for every order up to Nmax *)
Lemma round_c i N : (i < S d)%nat -> (N <= Nmax)%nat -> taylor_round d (taylor_list (poly_lie_deriv (fabs (ivp_rhs ivp))) (poly_comp1 i) N) M + 2 <= c.
Proof.
  intros Hi HN'. unfold c. apply Qplus_le_compat; [|apply Qle_refl].
  assert (R0 : forall N', In N' (seq 0 (S Nmax)) -> 0 <= round N').
  { intros N' I. apply in_seq in I. unfold round. clear Hi.
    assert (forall l, (forall j, In j l -> (j < S d)%nat) ->
      0 <= fold_right QArith_base.Qplus 0 (map (fun i => taylor_round d (taylor_list (poly_lie_deriv (fabs (ivp_rhs ivp))) (poly_comp1 i) N') M) l)) as Hl.
    { induction l as [|j l IH]; intros L; simpl; [lra|].
      pose proof (round_nonneg N' j ltac:(lia) (L j (or_introl eq_refl))) as H1.
      pose proof (IH (fun u U => L u (or_intror U))) as H2.
      apply (Qle_trans _ (0 + 0)); [lra|]. apply Qplus_le_compat; [exact H1|exact H2]. }
    apply Hl. intros j J. apply in_seq in J. lia. }
  apply (Qle_trans _ (round N)).
  - unfold round. apply (sum_ge (fun i => taylor_round d (taylor_list (poly_lie_deriv (fabs (ivp_rhs ivp))) (poly_comp1 i) N) M)); [|apply in_seq; lia].
    intros y Y'. apply in_seq in Y'. apply round_nonneg; lia.
  - apply (sum_ge round); [exact R0|apply in_seq; lia].
Qed.

Lemma c_ge2 : 2 <= c.
Proof. pose proof (round_c 0 0 ltac:(lia) ltac:(lia)). pose proof (round_nonneg 0 0 ltac:(lia) ltac:(lia)). lra. Qed.

Lemma half_pow m : 0 < qpow (1 # 2) m /\ Qeq (qpow 2 m * qpow (1 # 2) m) 1.
Proof.
  induction m as [|m [IH1 IH2]]; [split; reflexivity|]. split.
  - change (0 < (1 # 2) * qpow (1 # 2) m). apply Qmult_lt_0_compat; [reflexivity|auto].
  - change (Qeq (2 * qpow 2 m * ((1 # 2) * qpow (1 # 2) m)) 1).
    transitivity (2 * (1 # 2) * (qpow 2 m * qpow (1 # 2) m)); [ring|rewrite IH2; reflexivity].
Qed.

Lemma Qmult_le_l' u1 u2 u3 : 0 <= u3 -> u1 <= u2 -> u3 * u1 <= u3 * u2.
Proof. intros. rewrite !(Qmult_comm u3). apply Qmult_le_compat_r; auto. Qed.

(* the runs with guard g at precision w *)
Section Guard.
Variables (g w : Z).
Hypothesis g0 : (0 <= g)%Z.
Hypothesis gw : (g + 2 <= w)%Z.
Hypothesis Ga : 4 * a <= e2 (g / 4).
Hypothesis Gb : qpow 2 n * (K * (Qabs T + 1) + 4) <= e2 g.

Lemma w_nonneg : (0 <= w)%Z. Proof. lia. Qed.

(* the radii rho after time t, with the product P of n factors (1 - a h / n) <= e^(-a t):
   rho P^n <= (K t + 4) 2^-g *)
Definition errinv ss (y : @tuple (S d) Bt) := exists rho P, 0 <= rho /\ 0 <= P /\ P <= 1 /\
  1 - a * time ss / inject_Z (Z.of_nat n) <= P /\ rho * qpow P n * e2 g <= K * time ss + 4 /\
  forall i, (i < S d)%nat -> inject_Z (bt_e (tuple_nth i y (bt_zero w))) <= e2 w * rho.

Lemma errinv_bounded ss y rho P : grun D w g (order Nmax w) ss (ball_y0 D w) = Some y -> time ss <= T ->
  0 <= rho -> 0 <= P -> P <= 1 -> 1 - a * time ss / inject_Z (Z.of_nat n) <= P ->
  rho * qpow P n * e2 g <= K * time ss + 4 ->
  (forall i, (i < S d)%nat -> inject_Z (bt_e (tuple_nth i y (bt_zero w))) <= e2 w * rho) ->
  rho <= 1 /\ forall i, (i < S d)%nat -> boundedE w (tuple_nth i y (bt_zero w)) (Maj M rho 0).
Proof.
  intros E Tl rho0 P0 P1 Pa HI Hb.
  pose proof a_nonneg as a0. pose proof n_ge1 as n1. pose proof n_a as na. pose proof (time_nonneg ss) as t0.
  pose proof c_ge2 as c2. pose proof (e2_pos g g0) as Eg.
  assert (Ph : 1 # 2 <= P).
  { assert (a * time ss <= (1 # 2) * inject_Z (Z.of_nat n)) by (pose proof (Qle_Qabs T); nra).
    assert (a * time ss / inject_Z (Z.of_nat n) <= 1 # 2) by (apply Qle_shift_div_r; lra). lra. }
  assert (r1 : rho <= 1).
  { destruct (half_pow n) as [Hp H2]. set (hn := qpow (1 # 2) n) in *.
    assert (PP : hn <= qpow P n) by (apply qpow_mono; [discriminate|auto]).
    assert (X1 : rho * hn * e2 g <= K * (Qabs T + 1) + 4).
    { assert (rho * hn * e2 g <= rho * qpow P n * e2 g) by (apply Qmult_le_compat_r; [apply Qmult_le_compat_nonneg; lra|lra]).
      pose proof (Qle_Qabs T). assert (K * time ss <= K * (Qabs T + 1)) by (unfold K; nra). lra. }
    assert (X2 : (K * (Qabs T + 1) + 4) <= e2 g * hn).
    { assert (hn * (qpow 2 n * (K * (Qabs T + 1) + 4)) <= hn * e2 g) by (apply Qmult_le_l; auto).
      assert (Qeq (hn * (qpow 2 n * (K * (Qabs T + 1) + 4))) (K * (Qabs T + 1) + 4)) by (rewrite Qmult_assoc, (Qmult_comm hn), H2; ring).
      lra. }
    apply (Qmult_le_r _ _ (hn * e2 g)); [apply Qmult_lt_0_compat; auto|]. lra. }
  split; [exact r1|]. intros i Hi.
    assert (pw : (0 < Z.shiftl 1 w)%Z) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
    assert (E' : brun D w (order Nmax w) ss = Some y) by exact (grun_run D w g (order Nmax w) ss _ _ E).
    destruct (end_center D Y T B w ss y w_nonneg HY HB Tl E' i Hi) as [He Hc].
    specialize (Hb i Hi). set (b := tuple_nth i y (bt_zero w)) in *.
    pose proof (Qmake_mul_p (bt_m b) _ pw) as E1. pose proof (Qmake_mul_p (bt_e b) _ pw) as E2.
    pose proof (Qle_Qabs B). pose proof (e2_pos w w_nonneg).
    unfold boundedE. cbn [mc mr mu]. repeat split; try lra; auto; [apply M_nonneg|].
    set (u := bt_m b # Z.to_pos (Z.shiftl 1 w)) in *. set (v := bt_e b # Z.to_pos (Z.shiftl 1 w)) in *.
    set (W := e2 w) in *. pose proof (Qabs_nonneg B).
    assert (u * W <= (B + v) * W) by (apply Qmult_le_compat_r; lra).
    assert (B * W <= Qabs B * W) by (apply Qmult_le_compat_r; lra).
    assert (W * rho <= W * 1) by (apply Qmult_le_l; lra).
    unfold M. lra.
Qed.

Lemma errinv_step ss s y y' : grun D w g (order Nmax w) ss (ball_y0 D w) = Some y -> time (ss ++ cons s nil) <= T ->
  errinv ss y -> gstep D w g (order Nmax w) s y = Some y' -> errinv (ss ++ cons s nil) y'.
Proof.
  intros E Tl [rho [P [rho0 [P0 [P1 [Pa [HI Hb]]]]]]] Gs.
  pose proof a_nonneg as a0. pose proof n_ge1 as n1. pose proof c_ge2 as c2. pose proof M_nonneg as M0.
  pose proof (rq_nonneg (fabs (ivp_rhs ivp)) M) as q0. pose proof (rq_nonneg (fabs (ivp_rhs ivp)) (M + 1)) as q1.
  pose proof (e2_pos g g0) as Eg. pose proof (e2_pos w w_nonneg) as Ew.
  (* the checks of gstep *)
  unfold gstep in Gs. cbv zeta in Gs.
  destruct (Z.leb (g / 4) s && Z.leb (s + g) w && Qle_bool _ _)%bool eqn:C; [|discriminate].
  rewrite !andb_true_iff, !Z.leb_le, Qle_bool_iff in C. destruct C as [[Cs Csw] Ctr].
  assert (s0 : (0 <= s)%Z) by (pose proof (Z.div_pos g 4 g0 ltac:(lia)); lia).
  set (h := 1 # Z.to_pos (Z.shiftl 1 s)).
  pose proof (h_e2 s s0) as hs. fold h in hs.
  assert (h0 : 0 < h) by reflexivity.
  assert (Ts : Qeq (time (ss ++ cons s nil)) (time ss + h)) by apply time_snoc.
  assert (Tl0 : time ss <= T) by lra.
  destruct (errinv_bounded ss y rho P E Tl0 rho0 P0 P1 Pa HI Hb) as [r1 Hy].
  (* x = a h <= 1/4 *)
  assert (Es4 : 4 * a <= e2 s) by (apply (Qle_trans _ _ _ Ga), e2_mono; split; [apply Z.div_pos|]; lia).
  set (x := a * h).
  assert (x0 : 0 <= x) by (unfold x; nra).
  assert (x4 : x <= 1 # 4).
  { apply (Qmult_le_r _ _ (e2 s) (e2_pos s s0)). unfold x. rewrite <- Qmult_assoc, hs. lra. }
  assert (HrM : 2 * (h * rq d (fabs (ivp_rhs ivp)) M) <= 1) by (unfold x, a in x4; nra).
  assert (HrM1 : 2 * (h * rq d (fabs (ivp_rhs ivp)) (M + 1)) <= 1) by (unfold x, a in x4; nra).
  pose proof (step_bound (ivp_rhs ivp) w w_nonneg (Fis D) (order Nmax w) y y' M rho s (Fis_ok D) ltac:(unfold order; lia)
                M0 rho0 r1 Hy HrM HrM1 Gs) as By.
  set (tr := trunc _ _ _ s) in *.
  (* the error dl of a step: dl 2^g <= K h *)
  set (dl := tr + c / e2 w).
  assert (Kd : dl * e2 g <= K * h).
  { assert (Esg : Qeq (e2 (s + g)) (e2 s * e2 g)) by (apply shiftl_add; lia).
    assert (T1 : tr * e2 (s + g) <= 1).
    { assert (tr * e2 (s + g) <= (1 # Z.to_pos (Z.shiftl 1 (s + g))) * e2 (s + g)) as Ht by (apply Qmult_le_compat_r; [exact Ctr|apply Qlt_le_weak, e2_pos; lia]).
      rewrite h_e2 in Ht by lia. exact Ht. }
    assert (T2 : c / e2 w * e2 (s + g) <= c).
    { assert (e2 (s + g) <= e2 w) by (apply e2_mono; lia).
      assert (0 <= c / e2 w) by (apply Qle_shift_div_l; lra).
      assert (c / e2 w * e2 (s + g) <= c / e2 w * e2 w) by (apply Qmult_le_l'; lra).
      assert (Qeq (c / e2 w * e2 w) c) by (field; intros Z0; rewrite Z0 in Ew; discriminate). lra. }
    assert (D1 : dl * (e2 s * e2 g) <= K) by (rewrite <- Esg; unfold dl, K; lra).
    assert (Qeq (dl * e2 g) (dl * (e2 s * e2 g) * h)) by (transitivity (dl * e2 g * (h * e2 s)); [rewrite hs; ring|ring]).
    assert (dl * (e2 s * e2 g) * h <= K * h) by (apply Qmult_le_compat_r; lra). lra. }
  assert (dl0 : 0 <= dl).
  { assert (0 <= tr) by (unfold tr, trunc; apply Qmult_le_0_compat; [apply qpow_nonneg; discriminate|]; apply Qmult_le_0_compat; [discriminate|]; apply qpow_nonneg;
      apply Qmult_le_0_compat; [apply (radius_bounded (ivp_rhs ivp) w w_nonneg y M rho M0 rho0 r1 Hy)|unfold QArith_base.Qle; simpl; lia]).
    assert (0 <= c / e2 w) by (apply Qle_shift_div_l; lra). unfold dl; lra. }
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
  - (* (rho (1 + x) + dl) (P (1 - x/z))^n <= rho P^n + dl, by growth *)
    rewrite qpow_mul. set (QP := qpow P n) in *. set (QX := qpow (1 - x / z) n).
    assert (Gr : (1 + x) * QX <= 1) by (apply growth; [unfold n; lia|auto|fold z; lra]).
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
    assert (Qeq (K * (time ss + h) + 4) (K * time ss + 4 + K * h)) by ring.
    lra.
  - intros i Hi. specialize (By i Hi). pose proof (round_c i (order Nmax w) Hi (order_le _ _)).
    assert (Ex : Qeq (2 * h * (rq d (fabs (ivp_rhs ivp)) (M + 1) + rq d (fabs (ivp_rhs ivp)) M)) x) by (unfold x, a; ring).
    fold h in By. rewrite Ex in By.
    assert (Qeq (e2 w * (rho * (1 + x) + dl)) (e2 w * (rho * (1 + x) + tr) + e2 w * (c / e2 w))) by (unfold dl; ring).
    assert (Qeq (e2 w * (c / e2 w)) c) by (field; intros Z0; rewrite Z0 in Ew; discriminate).
    lra.
Qed.

Lemma errinv_all ss : forall y, grun D w g (order Nmax w) ss (ball_y0 D w) = Some y -> time ss <= T -> errinv ss y.
Proof.
  induction ss as [|s ss IH] using rev_ind; intros y E Tl.
  - injection E as <-. pose proof (e2_pos w w_nonneg) as Ew.
    exists (4 / e2 w), 1. repeat split.
    + apply Qle_shift_div_l; lra.
    + discriminate.
    + apply Qle_refl.
    + change (time nil) with 0. assert (Qeq (a * 0 / inject_Z (Z.of_nat n)) 0) by (unfold Qdiv; ring). lra.
    + rewrite qpow_one. change (time nil) with 0.
      assert (e2 g <= e2 w) by (apply e2_mono; lia).
      assert (Qeq (4 / e2 w * 1 * e2 w) 4) by (field; intros Z0; rewrite Z0 in Ew; discriminate).
      assert (0 <= 4 / e2 w) by (apply Qle_shift_div_l; lra).
      assert (4 / e2 w * 1 * e2 g <= 4 / e2 w * 1 * e2 w) by (apply Qmult_le_l'; lra). lra.
    + intros i Hi. unfold ball_y0. rewrite (tuple_map_nth _ _ _ _ (tuple_nth i (start D) zero)) by auto.
      assert (Q4 : Qeq (e2 w * (4 / e2 w)) 4) by (field; intros Z0; rewrite Z0 in Ew; discriminate).
      rewrite Q4. change 4 with (inject_Z 4). rewrite <- Zle_Qle. apply bt_of_e, w_nonneg.
  - rewrite grun_snoc in E. destruct (grun D w g (order Nmax w) ss (ball_y0 D w)) as [y1|] eqn:E1; [|discriminate].
    assert (Tl0 : time ss <= T).
    { rewrite time_snoc in Tl. assert (0 < 1 # Z.to_pos (Z.shiftl 1 s)) by reflexivity. lra. }
    exact (errinv_step ss s y1 y E1 Tl (IH y1 eq_refl Tl0) E).
Qed.
(* the step size chosen at a ball of a run before T is >= 2^-(g + Lx), and the step
   succeeds when it fits the precision *)
Lemma step_choice wmax ss y : (g + Lx <= wmax)%Z ->
  grun D w g (order Nmax w) ss (ball_y0 D w) = Some y -> time ss <= T ->
  let kw := weight_exp w y in let r := radius w kw (ball_rhs w d (ivp_rhs ivp)) y in
  let s := shrink g (order Nmax w) kw r (Z.max (g / 4) (Z.log2_up (Qceiling (4 * (r + 1))))) (Z.to_nat wmax) in
  (0 <= s <= g + Lx)%Z /\ ((s + g <= w)%Z -> exists y', gstep D w g (order Nmax w) s y = Some y').
Proof.
  intros Gx E Tl kw r s. pose proof M_nonneg as M0. pose proof Lx_nonneg as Lx0.
  pose proof (Z.div_pos g 4 g0 ltac:(lia)) as g4. pose proof (Z.div_le_upper_bound g 4 g ltac:(lia) ltac:(lia)) as g4g.
  destruct (errinv_all ss y E Tl) as [rho [P [rho0 [P0 [P1 [Pa [HI Hb]]]]]]].
  destruct (errinv_bounded ss y rho P E Tl rho0 P0 P1 Pa HI Hb) as [r1 Hy].
  destruct (radius_bounded (ivp_rhs ivp) w w_nonneg y M rho M0 rho0 r1 Hy) as [R0 RR]. fold Rm kw r in RR, R0.
  pose proof (weight_le w w_nonneg y M rho M0 r1 Hy) as Kk. fold kw in Kk.
  destruct (step_exp r R0) as [L0 [L1 _]].
  set (L := Z.log2_up (Qceiling (4 * (r + 1)))) in *.
  assert (LLM : (L <= LM)%Z) by (apply Z.log2_up_le_mono, Qceiling_resp_le; lra).
  destruct (shrink_spec g (order Nmax w) kw r (g + Lx) (Z.to_nat wmax) (Z.max (g / 4) L)) as [[S1 S2] Ctr].
  { intros s' _ Hs'. apply trunc_small; auto. unfold order. lia. }
  { lia. }
  fold s in S1, S2, Ctr. split; [unfold Lx in *; lia|]. intros Hsw.
  assert (s0 : (0 <= s)%Z) by lia.
  (* q = r 2^-s <= 1/4 *)
  assert (q4 : r * (1 # Z.to_pos (Z.shiftl 1 s)) <= 1 # 4).
  { assert (e2 L <= e2 s) by (apply e2_mono; lia).
    apply (Qmult_le_r _ _ (e2 s) (e2_pos s s0)). rewrite <- Qmult_assoc, h_e2 by exact s0. lra. }
  unfold gstep. cbv zeta. fold kw r.
  assert (C : (Z.leb (g / 4) s && Z.leb (s + g) w && Qle_bool (trunc (order Nmax w) kw r s) (1 # Z.to_pos (Z.shiftl 1 (s + g))))%bool = true).
  { rewrite !andb_true_iff, !Z.leb_le, Qle_bool_iff. repeat split; [lia|lia|exact Ctr]. }
  rewrite C. unfold step. cbv zeta. fold kw r.
  assert (C' : (Qle_bool (r * (1 # Z.to_pos (Z.shiftl 1 s))) (1 # 4) && Z.leb 0 s && Z.leb s w)%bool = true).
  { rewrite !andb_true_iff, !Z.leb_le, Qle_bool_iff. repeat split; [exact q4|lia|lia]. }
  rewrite C'. eexists. reflexivity.
Qed.
End Guard.
(* the steps reach T: every step before T has size >= 2^-(g + Lx) and succeeds when it
   fits the precision; the precision is raised at most (wmax - w) / 4 times, each time
   with at most k0 + 1 iterations after it *)
Section Steps.
Variables (wmax : Z) (k0 : nat).
Let g := guard wmax.
Hypothesis Ga : 4 * a <= e2 (g / 4).
Hypothesis Gb : qpow 2 n * (K * (Qabs T + 1) + 4) <= e2 g.
Hypothesis Gw : (2 * g + Lx + 4 <= wmax)%Z.
Hypothesis Hk0 : T <= inject_Z (Z.of_nat k0) * (1 # Z.to_pos (Z.shiftl 1 (g + Lx))).

Lemma steps_reach f : forall k w rss tn y, (wstart wmax <= w <= wmax)%Z ->
  grun D w g (order Nmax w) (rev rss) (ball_y0 D w) = Some y ->
  Qeq (tn # Z.to_pos (Z.shiftl 1 w)) (time (rev rss)) ->
  (forall s, In s rss -> (0 <= s <= g + Lx)%Z) -> (length rss + k = k0)%nat ->
  (Z.to_nat (wmax - w) * S k0 + k < f)%nat ->
  T <= time (snd (steps D T k0 wmax g f k w rss tn y)).
Proof.
  assert (g0 : (0 <= g)%Z) by (unfold g, guard; lia). pose proof Lx_nonneg as Lx0.
  induction f as [|f IH]; intros k w rss tn y W E Tn Hs Hk Hf; [lia|].
  destruct k as [|k]; cbn [steps].
  { cbn [snd]. eapply Qle_trans; [exact Hk0|]. rewrite <- Hk, Nat.add_0_r, <- length_rev.
    apply time_lower. intros s I. apply Hs, in_rev, I. }
  destruct (Qle_bool T (tn # Z.to_pos (Z.shiftl 1 w))) eqn:Q.
  { cbn [snd]. rewrite <- Tn. apply Qle_bool_iff, Q. }
  assert (Tl : time (rev rss) <= T) by (rewrite <- Tn; apply Qlt_le_weak, Qnot_le_lt; intros L; apply Qle_bool_iff in L; congruence).
  unfold wstart, wc in W.
  pose proof (step_choice g w g0 ltac:(lia) Ga Gb wmax (rev rss) y ltac:(lia) E Tl) as SC. cbv zeta in SC. cbv zeta.
  set (s := shrink _ _ _ _ _ _) in *. destruct SC as [Ss Gs].
  destruct (Z.leb (s + g) w) eqn:Sw.
  - apply Z.leb_le in Sw. destruct (Gs Sw) as [y' Gy]. rewrite Gy. apply IH; auto.
    + cbn [rev]. rewrite grun_snoc, E. exact Gy.
    + cbn [rev]. rewrite time_snoc, <- Tn.
      assert (Ew : Z.shiftl 1 w = (Z.shiftl 1 (w - s) * Z.shiftl 1 s)%Z) by (rewrite !Z.shiftl_1_l, <- Z.pow_add_r by lia; f_equal; lia).
      rewrite Ew. assert (0 < Z.shiftl 1 (w - s))%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (0 < Z.shiftl 1 s)%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      set (A := Z.shiftl 1 (w - s)) in *. set (S' := Z.shiftl 1 s) in *.
      unfold Qeq. cbn [Qnum Qden QArith_base.Qplus]. rewrite !Pos2Z.inj_mul, !Z2Pos.id by lia. nia.
    + intros s' [<-|I]; [lia|auto].
    + cbn [length]. lia.
    + lia.
  - apply Z.leb_gt in Sw.
    destruct (Z.ltb wmax (w + 4)) eqn:Wl; [apply Z.ltb_lt in Wl; lia|].
    assert (RR : (Z.to_nat (wmax - w) = Z.to_nat (wmax - (w + 4)) + 4)%nat) by lia.
    destruct (grun D (w + 4) g (order Nmax (w + 4)) (rev rss) (ball_y0 D (w + 4))) as [y'|] eqn:R; apply IH; auto; try (unfold wstart, wc; lia).
    all: try (rewrite RR in Hf; nia).
    all: try (intros s' []).
    all: try (unfold time; cbn; unfold Qeq; cbn; reflexivity).
    transitivity (tn # Z.to_pos (Z.shiftl 1 w)); [|exact Tn]. rewrite Z.shiftl_mul_pow2 by lia.
    assert (0 < Z.shiftl 1 w)%Z by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
    assert (Ew : Z.shiftl 1 (w + 4) = (Z.shiftl 1 w * 2 ^ 4)%Z) by (rewrite !Z.shiftl_1_l, Z.pow_add_r by lia; reflexivity).
    rewrite Ew. unfold Qeq. cbn [Qnum Qden]. rewrite !Z2Pos.id by lia. nia.
Qed.
End Steps.

(* if the solution of the IVP exists on [0, T] and is bounded by B there, then choose_steps
   reaches T for every large enough bound wmax on the precision and enough steps k *)
Theorem solver_reaches_bounded : exists w0, forall wmax, (w0 <= wmax)%Z ->
  exists k0, forall k, (k0 <= k)%nat -> T <= time (snd (choose_steps D T k wmax)).
Proof.
  destruct (e2_large (4 * a)) as [j1 [j10 J1]].
  destruct (e2_large (qpow 2 n * (K * (Qabs T + 1) + 4))) as [j2 [j20 J2]].
  pose proof Lx_nonneg as Lx0.
  exists (32 + 16 * j1 + 4 * j2 + 2 * Lx)%Z. intros wmax Hw.
  assert (Hg : (j1 <= guard wmax / 4 /\ j2 <= guard wmax /\ 2 * guard wmax + Lx + 4 <= wmax /\ 20 + guard wmax <= wmax)%Z).
  { assert (Q1 : (4 * ((wmax - 20) / 4) <= wmax - 20)%Z) by (apply Z.mul_div_le; lia).
    assert (Q2 : (wmax - 20 < 4 * ((wmax - 20) / 4) + 4)%Z)
      by (pose proof (Z.mod_pos_bound (wmax - 20) 4 ltac:(lia)); pose proof (Z.div_mod (wmax - 20) 4 ltac:(lia)); lia).
    assert (Eg : guard wmax = ((wmax - 20) / 4)%Z) by (unfold guard, wc; lia).
    rewrite Eg. set (q := ((wmax - 20) / 4)%Z) in *.
    split; [apply Z.div_le_lower_bound; lia|lia]. }
  set (g := guard wmax) in *.
  exists (Z.to_nat (Qceiling (Qabs T * e2 (g + Lx)))). intros k Hk.
  assert (g0 : (0 <= g)%Z) by (unfold g, guard; lia).
  unfold choose_steps. apply steps_reach; fold g.
  - apply (Qle_trans _ _ _ J1), e2_mono. lia.
  - apply (Qle_trans _ _ _ J2), e2_mono. lia.
  - lia.
  - pose proof (e2_pos (g + Lx) ltac:(lia)) as E0. pose proof (h_e2 (g + Lx) ltac:(lia)) as hE.
    set (h := 1 # Z.to_pos (Z.shiftl 1 (g + Lx))) in *.
    assert (h0 : 0 <= h) by (unfold h, QArith_base.Qle; simpl; lia).
    assert (C : Qabs T * e2 (g + Lx) <= inject_Z (Z.of_nat k)).
    { apply (Qle_trans _ _ _ (Qle_ceiling _)). rewrite <- Zle_Qle.
      assert (0 <= Qceiling (Qabs T * e2 (g + Lx)))%Z.
      { assert (Hc0 : inject_Z 0 <= inject_Z (Qceiling (Qabs T * e2 (g + Lx))))
          by (apply (Qle_trans _ (Qabs T * e2 (g + Lx))); [change (inject_Z 0) with 0; apply Qmult_le_0_compat; [apply Qabs_nonneg|lra]|apply Qle_ceiling]).
        rewrite <- Zle_Qle in Hc0. exact Hc0. }
      lia. }
    assert (Qabs T * e2 (g + Lx) * h <= inject_Z (Z.of_nat k) * h) by (apply Qmult_le_compat_r; auto).
    assert (Qeq (Qabs T * e2 (g + Lx) * h) (Qabs T)) by (rewrite <- Qmult_assoc, (Qmult_comm _ h), hE; ring).
    pose proof (Qle_Qabs T). lra.
  - unfold wstart, wc. change (guard wmax) with g. lia.
  - reflexivity.
  - unfold time. cbn. unfold Qeq. cbn. reflexivity.
  - intros s [].
  - reflexivity.
  - nia.
Qed.
End Reach.

(* if the IVP has a solution on [0, T], then choose_steps reaches T for every large enough
   bound wmax on the precision and enough steps k: the solution is bounded on [0, T]
   (solution_bound) *)
Section Reaches.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Ev : Type} `{NormedAlgebra (CR := CR) Ev} `{!BanachSpace (CR := CR) Ev}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := Ev) (Bt := Bt)} `{BZ : !BallSize Bt} `{BA : !BallApprox Ev Bt}
  `{AS : !ApproxSound (CR := CR) (E := Ev) (Bt := Bt)} `{SS : !SizeSound (CR := CR) (E := Ev) (Bt := Bt)} `{BB : !BallBounds Bt}.
Context {Cf : Type} `{C_opp : RawRingWithOpp (A := Cf)} `{CV : !CoeffVal Cf Ev} `{CB : !CoeffBall Cf Bt}
  `{CS : !CoeffsSound (CR := CR) (E := Ev) (Bt := Bt) (C := Cf)} `{CN : !CoeffNorm Cf} `{CNS : !CoeffNormSound Cf Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := Cf) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

Theorem solver_reaches (HN : (1 <= Nmax)%nat) (Y : CRcarrier CR -> @tuple (S d) Ev) (T : Q) :
  ivp_solution (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0, forall wmax, (w0 <= wmax)%Z ->
    exists k0, forall k, (k0 <= k)%nat -> T <= time (snd (choose_steps D T k wmax)).
Proof.
  intros HY.
  destruct (solution_bound (poly_field (pE (E := Ev) d ivp.(ivp_rhs))) (poly_field_lip d (pE (E := Ev) d ivp.(ivp_rhs))) (inject_Q 0) (inject_Q T) Y (snd HY)) as [B [_ HB]].
  apply (solver_reaches_bounded D HN Y T B HY).
  intros t It i Hi. rewrite (tuple_nth_default (Y t) i zero (vzero (CR := CR))) by lia.
  assert (Hi' : (i < S d)%nat) by lia.
  exact (CRle_trans _ _ _ (norm_le_max_norm (CR := CR) (Y t) i Hi') (HB t It)).
Qed.
End Reaches.

(* the real instance (ballreal.v) *)
Corollary solver_reaches_real {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax) (HN : (1 <= Nmax)%nat)
  (Y : BR -> @tuple (S d) BR) (T : Q) :
  ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (y0A D) (inject_Q T) Y ->
  exists w0, forall wmax, (w0 <= wmax)%Z ->
    exists k0, forall k, (k0 <= k)%nat -> T <= time (snd (choose_steps (Bt := ball) D T k wmax)).
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := ball) D HN Y T). Qed.
