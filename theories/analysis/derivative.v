(* Uniform derivatives, and the projection of the reals onto an interval. *)
From Stdlib Require Import Qminmax Classes.CRelationClasses QArith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers normedspace.

(* Uniform derivatives of functions A -> E on a domain D, for a normed module E over a normed
   algebra A (is_derivative_on): f' is the derivative of f on D if for every rational eps > 0
   there is a rational delta > 0 such that for x, y in D with |y - x| <= delta
     |f y - f x - (y - x) f' x| <= eps |y - x|.
   The modulus eps |-> delta is part of a derivative, so derivatives are in Type.
   A = R acting by scalar multiplication on an interval [a, b] gives the usual uniform
   derivative of Bishop (is_derivative); A = C gives complex differentiability, A acting on
   itself the differentiability of Lorch. *)
Section Derivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Definition in_interval (a b x : R) := a <= x /\ x <= b.

Lemma half_pos eps : Qlt 0%Q eps -> Qlt 0%Q (eps / 2)%Q.
Proof. intros. unfold Qdiv. apply Qmult_lt_0_compat; [assumption|reflexivity]. Qed.

Lemma inject_Q_half eps : inject_Q eps == inject_Q (eps / 2)%Q + inject_Q (eps / 2)%Q.
Proof.
  rewrite <- archimedean.Qplus. apply injectQ_proper. unfold SetoidClass.equiv. simpl. field.
Qed.

(* |h| <= r puts h in [-r, r] *)
Lemma abs_interval (h r : R) : abs h <= r -> in_interval (- r) r h.
Proof.
  intros Hh. split.
  - setoid_replace h with (- - h) by ring. apply le_opp.
    apply (le_trans _ _ _ (le_abs (- h))). rewrite abs_opp. auto.
  - apply (le_trans _ _ _ (le_abs h) Hh).
Qed.

Section Module.
Context {A E : Type} `{NormedAlgebra (CR := CR) A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.

(* the estimate for one eps and delta *)
Definition deriv_bound_on (D : A -> Prop) (f f' : A -> E) (eps delta : Q) : Prop :=
  forall x y, D x -> D y -> `|vsub y x| <= inject_Q delta ->
    `|vsub (vsub (f y) (f x)) (act (vsub y x) (f' x))| <= inject_Q eps * `|vsub y x|.

Definition is_derivative_on (D : A -> Prop) (f f' : A -> E) : Type :=
  forall eps, Qlt 0%Q eps -> {delta : Q | Qlt 0%Q delta /\ deriv_bound_on D f f' eps delta}.

(* a derivative on D is a derivative on every subset of D *)
Lemma is_derivative_on_mono (D D' : A -> Prop) (f f' : A -> E) :
  (forall x, D' x -> D x) -> is_derivative_on D f f' -> is_derivative_on D' f f'.
Proof.
  intros S Df eps He. destruct (Df eps He) as [d [Pd B]]. exists d. split; [exact Pd|].
  intros x y X Y. apply B; auto.
Defined.

(* the difference of two differentiable functions *)
Lemma deriv_vsub (D : A -> Prop) (f f' g g' : A -> E) : is_derivative_on D f f' -> is_derivative_on D g g' ->
  is_derivative_on D (fun t => vsub (f t) (g t)) (fun t => vsub (f' t) (g' t)).
Proof.
  intros Df Dg eps Heps.
  destruct (Df _ (half_pos eps Heps)) as [d1 [H1 S1]]. destruct (Dg _ (half_pos eps Heps)) as [d2 [H2 S2]].
  exists (Qmin d1 d2). split; [apply Q.min_glb_lt; auto|].
  intros x y Hx Hy Hd. cbv beta.
  assert (E1 := S1 x y Hx Hy (le_trans _ _ _ Hd (archimedean.Qle _ _ (Q.le_min_l d1 d2)))).
  assert (E2 := S2 x y Hx Hy (le_trans _ _ _ Hd (archimedean.Qle _ _ (Q.le_min_r d1 d2)))).
  pose proof (act_approx (f y) (f x) (f' x) (g y) (g x) (g' x) (vsub y x)) as Ap.
  set (G := vsub (vsub (vsub (f y) (g y)) (vsub (f x) (g x))) (act (vsub y x) (vsub (f' x) (g' x)))) in *.
  assert (Eq : G == vsub (vsub (vsub (f y) (f x)) (act (vsub y x) (f' x))) (vsub (vsub (g y) (g x)) (act (vsub y x) (g' x)))).
  { rewrite Ap, vaddC. symmetry. apply vsub_vadd_l. }
  rewrite Eq. apply (le_trans _ _ _ (norm_vsub_le _ _)).
  rewrite (inject_Q_half eps).
  setoid_replace ((inject_Q (eps / 2)%Q + inject_Q (eps / 2)%Q) * `|vsub y x|)
    with (inject_Q (eps / 2)%Q * `|vsub y x| + inject_Q (eps / 2)%Q * `|vsub y x|) by ring.
  apply le_le_plus_le; auto.
Qed.
(* a differentiable function respects equality on D *)
Lemma deriv_proper_on (D : A -> Prop) (f f' : A -> E) (Df : is_derivative_on D f f') x y :
  D x -> D y -> x == y -> f x == f y.
Proof.
  intros Ix Iy Exy. symmetry. apply vsub_eq.
  destruct (Df 1%Q ltac:(reflexivity)) as [del [Pd Sd]].
  assert (Z : vsub y x == vzero) by (rewrite Exy; apply vsub_diag).
  assert (Dl : `|vsub y x| <= inject_Q del) by (rewrite Z, norm_vzero; apply inject_Q_nonneg; lra).
  pose proof (Sd x y Ix Iy Dl) as S.
  assert (V : act (vsub y x) (f' x) == vzero).
  { rewrite Z. transitivity (act (vsub (vzero : A) vzero) (f' x)); [apply act_proper; [symmetry; apply vsub_diag|reflexivity]|].
    rewrite act_vsub_l. apply vsub_diag. }
  rewrite V, vsub_vzero, Z, norm_vzero in S. apply (le_trans _ _ _ S). setoid_replace (inject_Q 1 * 0) with (0 : R) by ring. apply le_refl.
Qed.

(* the estimate with f' taken at the other point *)
Lemma deriv_bound_swap_on (D : A -> Prop) (f f' : A -> E) eps delta x y : deriv_bound_on D f f' eps delta ->
  D x -> D y -> `|vsub y x| <= inject_Q delta ->
  `|vsub (vsub (f y) (f x)) (act (vsub y x) (f' y))| <= inject_Q eps * `|vsub y x|.
Proof.
  intros Db Ix Iy Hr. rewrite norm_vsub_sym in Hr. pose proof (Db y x Iy Ix Hr) as S. rewrite (norm_vsub_sym x y) in S.
  rewrite <- norm_vopp, <- vsub_vopp, !vopp_vsub, <- act_vopp_l, vopp_vsub. exact S.
Qed.

(* reflecting time t |-> -t *)
Lemma deriv_reflect_on (D : A -> Prop) (g g' : A -> E) : is_derivative_on D g g' ->
  is_derivative_on (fun t => D (vopp t)) (fun t => g (vopp t)) (fun t => vopp (g' (vopp t))).
Proof.
  intros Dg eps He. destruct (Dg eps He) as [del [Pd Sd]]. exists del. split; [exact Pd|].
  intros x y X Y Hxy. cbv beta.
  assert (Ey : vsub (vopp y) (vopp x) == vopp (vsub y x)) by apply vsub_vopp.
  pose proof (Sd (vopp x) (vopp y) X Y) as S. rewrite Ey, norm_vopp in S. specialize (S Hxy).
  rewrite act_vopp_r, <- act_vopp_l. exact S.
Qed.

(* adding a constant *)
Lemma is_derivative_on_vadd_const (D : A -> Prop) (c : E) (f f' : A -> E) :
  is_derivative_on D f f' -> is_derivative_on D (fun t => vadd c (f t)) f'.
Proof.
  intros Df eps Eps. destruct (Df eps Eps) as [delta [Dl B]]. exists delta. split; auto.
  intros x y X Y XY. cbv beta. rewrite vsub_vadd, vsub_diag, vadd0_l. apply B; auto.
Defined.

(* f and f' may be changed on D *)
Lemma is_derivative_on_ext (D : A -> Prop) (f f' g g' : A -> E) : (forall x, D x -> f x == g x) ->
  (forall x, D x -> f' x == g' x) -> is_derivative_on D f f' -> is_derivative_on D g g'.
Proof.
  intros Ef Ef' Df eps He. destruct (Df eps He) as [delta [Dl B]]. exists delta. split; auto.
  intros x y X Y XY. rewrite <- (Ef x X), <- (Ef y Y), <- (Ef' x X). apply B; auto.
Defined.
End Module.

Section General.
Context {E} `{NormedSpace (CR := CR) E}.

(* real time on an interval, acting by scalar multiplication *)
Definition deriv_bound (f f' : R -> E) (a b : R) (eps delta : Q) : Prop :=
  deriv_bound_on (NormedModule0 := scalar_module) (in_interval a b) f f' eps delta.

Definition is_derivative (f f' : R -> E) (a b : R) : Type :=
  is_derivative_on (NormedModule0 := scalar_module) (in_interval a b) f f'.

(* the estimate written with real operations *)
Lemma deriv_bound_elim (f f' : R -> E) a b eps delta : deriv_bound f f' a b eps delta ->
  forall x y, in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
    `|vsub (vsub (f y) (f x)) (vscale (y - x) (f' x))| <= inject_Q eps * abs (y - x).
Proof. exact id. Qed.

Lemma deriv_bound_intro (f f' : R -> E) a b eps delta :
  (forall x y, in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
    `|vsub (vsub (f y) (f x)) (vscale (y - x) (f' x))| <= inject_Q eps * abs (y - x)) ->
  deriv_bound f f' a b eps delta.
Proof. exact id. Qed.

(* a derivative on [a, b] is a derivative on every subinterval *)
Lemma is_derivative_restrict (f f' : R -> E) a b a' b' :
  a <= a' -> b' <= b -> is_derivative f f' a b -> is_derivative f f' a' b'.
Proof.
  intros A1 B1 D eps Eps. destruct (D eps Eps) as [delta [Dl B]]. pose proof (deriv_bound_elim _ _ _ _ _ _ B) as B'; clear B; rename B' into B. exists delta. split; auto. apply deriv_bound_intro.
  intros x y [X0 X1] [Y0 Y1] XY. apply B; auto; split;
    solve [apply (le_trans _ _ _ A1); auto|apply (le_trans _ b'); auto].
Qed.

(* f and f' may be changed on [a, b] *)
Lemma is_derivative_ext_on (f f' g g' : R -> E) a b : (forall x, in_interval a b x -> f x == g x) ->
  (forall x, in_interval a b x -> f' x == g' x) -> is_derivative f f' a b -> is_derivative g g' a b.
Proof. exact (is_derivative_on_ext _ f f' g g'). Defined.

Lemma is_derivative_ext (f f' g g' : R -> E) a b : (forall x, f x == g x) -> (forall x, f' x == g' x) ->
  is_derivative f f' a b -> is_derivative g g' a b.
Proof. intros Ef Ef'. apply is_derivative_ext_on; auto. Qed.
(* a differentiable function respects equality *)
Lemma deriv_proper (f f' : R -> E) a b (D : is_derivative f f' a b) x y :
  in_interval a b x -> in_interval a b y -> x == y -> f x == f y.
Proof. exact (deriv_proper_on _ f f' D x y). Qed.

(* the estimate at (y, x), written with the difference f y - f x *)
Lemma deriv_bound_swap (f f' : R -> E) a b eps delta x y : deriv_bound f f' a b eps delta ->
  in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
  `|vsub (vsub (f y) (f x)) (vscale (y - x) (f' y))| <= inject_Q eps * abs (y - x).
Proof. exact (deriv_bound_swap_on _ f f' eps delta x y). Qed.
End General.

(* for real-valued functions the estimate reads |f y - f x - f' x (y - x)| <= eps |y - x| *)
Lemma deriv_bound_real (f f' : R -> R) a b eps delta : deriv_bound f f' a b eps delta <->
  forall x y, in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
    abs (f y - f x - f' x * (y - x)) <= inject_Q eps * abs (y - x).
Proof.
  assert (C : forall x y, `|vsub (vsub (f y) (f x)) (vscale (y - x) (f' x))| == abs (f y - f x - f' x * (y - x))).
  { intros x y. cbn. apply abs_proper. ring. }
  split; intros B x y X Y XY; [rewrite <- C|rewrite C]; apply B; auto.
Qed.

(* for f : R -> R, is_derivative is the uniform derivative of Bishop and Bridges:
   |f y - f x - f' x (y - x)| <= eps |y - x| whenever x, y in [a, b] and |y - x| <= delta(eps) *)
Definition bishop_derivative (f f' : R -> R) (a b : R) : Type :=
  forall eps, Qlt 0%Q eps -> {delta : Q | Qlt 0%Q delta /\
    forall x y, in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
      abs (f y - f x - f' x * (y - x)) <= inject_Q eps * abs (y - x)}.

Lemma is_derivative_bishop (f f' : R -> R) a b :
  (is_derivative f f' a b -> bishop_derivative f f' a b) * (bishop_derivative f f' a b -> is_derivative f f' a b).
Proof.
  split; intros D eps He; destruct (D eps He) as [d [Hd B]]; exists d; split; auto.
  - exact (proj1 (deriv_bound_real f f' a b eps d) B).
  - exact (proj2 (deriv_bound_real f f' a b eps d) B).
Defined.

(* finitely many deltas have a common lower bound *)
Lemma common_delta (P : nat -> Q -> Prop) d :
  (forall i q q', Qlt 0%Q q' -> QArith_base.Qle q' q -> P i q -> P i q') ->
  (forall i, (i < d)%nat -> {q | Qlt 0%Q q /\ P i q}) ->
  {q | Qlt 0%Q q /\ forall i, (i < d)%nat -> P i q}.
Proof.
  intros Mono. induction d as [|d IH]; intros H.
  - exists 1%Q. split; [reflexivity|intros; lia].
  - destruct IH as [q [Q HQ]]; [intros i Hi; apply H; lia|].
    destruct (H d ltac:(lia)) as [q' [Q' HQ']].
    exists (Qmin q q'). split; [apply Q.min_glb_lt; auto|].
    intros i Hi. destruct (PeanoNat.Nat.eq_dec i d) as [->|N].
    + apply (Mono _ q'); auto; [apply Q.min_glb_lt; auto|apply Q.le_min_r].
    + apply (Mono _ q); auto; [apply Q.min_glb_lt; auto|apply Q.le_min_l|apply HQ; lia].
Defined.

(* on E^d with the maximum norm, the derivative is componentwise *)
Section Components.
Context {A E : Type} `{NormedAlgebra (CR := CR) A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.

Lemma is_derivative_on_components {d} (D : A -> Prop) (f f' : A -> E^d) :
  iffT (is_derivative_on D f f')
    (forall i, (i < d)%nat -> is_derivative_on D (fun t => tuple_nth i (f t) vzero) (fun t => tuple_nth i (f' t) vzero)).
Proof.
  assert (C : forall x y i, (i < d)%nat ->
    tuple_nth i (vsub (vsub (f y) (f x)) (act (vsub y x) (f' x))) vzero ==
    vsub (vsub (tuple_nth i (f y) vzero) (tuple_nth i (f x) vzero)) (act (vsub y x) (tuple_nth i (f' x) vzero))).
  { intros x y i Hi. rewrite !vsub_nth by auto. cbn [act tuple_module]. rewrite act_nth by auto. reflexivity. }
  split.
  - intros Df i Hi eps Ep. destruct (Df eps Ep) as [delta [Dl B]]. exists delta. split; auto.
    intros x y X Y XY. rewrite <- C by auto.
    apply (le_trans _ _ _ (norm_le_max_norm _ i Hi)). apply B; auto.
  - intros Df eps Ep.
    destruct (common_delta (fun i delta => deriv_bound_on D (fun t => tuple_nth i (f t) vzero) (fun t => tuple_nth i (f' t) vzero) eps delta) d)
      as [delta [Dl B]].
    + intros i q q' _ Le Bq x y X Y XY. apply Bq; auto.
      apply (le_trans _ _ _ XY). apply archimedean.Qle, Le.
    + intros i Hi. apply Df; auto.
    + exists delta. split; auto. intros x y X Y XY.
      apply max_norm_lub; [apply mul_pos_pos; [apply inject_Q_nonneg; apply Qlt_le_weak; auto|apply norm_nonneg]|].
      intros i Hi. rewrite C by auto. apply (B i Hi); auto.
Defined.
End Components.

Section RealComponents.
Context {E} `{NormedSpace (CR := CR) E}.

Lemma is_derivative_components {d} (f f' : R -> E^d) a b :
  iffT (is_derivative f f' a b)
    (forall i, (i < d)%nat -> is_derivative (fun t => tuple_nth i (f t) vzero) (fun t => tuple_nth i (f' t) vzero) a b).
Proof. exact (is_derivative_on_components (NormedModule0 := scalar_module) (in_interval a b) f f'). Defined.
End RealComponents.
End Derivative.

(* turn a hypothesis deriv_bound into its form with real operations *)
Ltac real_bound H := let H' := fresh in
  pose proof (deriv_bound_elim _ _ _ _ _ _ H) as H'; clear H; rename H' into H.

(* The projection of a real t onto [0, b] (interval_proj) and onto [-b, b] (sym_proj):
   total functions that are the identity on the interval, used to extend functions
   defined on an interval. *)

Section IntervalProjection.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring PrRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Section Projection.
Variables (b : R) (b0 : 0 <= b).

(* interval_proj b t = (|t| + b - |t - b|) / 2 lies in [0, b], is t on [0, b], 0 for t <= 0 and b for t >= b *)
Definition interval_proj t := inv2 * (abs t + b - abs (t - b)).

Lemma sub_nonneg u v : u <= v -> 0 <= v - u.
Proof. intros. setoid_replace (0 : R) with (u - u) by ring. apply le_plus_compat. auto. Qed.

Lemma interval_proj_id t : in_interval 0 b t -> interval_proj t == t.
Proof.
  intros [T0 T1]. unfold interval_proj. rewrite (abs_pos t T0), (abs_neg (t - b)).
  - setoid_replace (t + b - - (t - b)) with ((1 + 1) * t) by ring. apply inv2_twice.
  - setoid_replace (0 : R) with (b - b) by ring. apply le_plus_compat. auto.
Qed.

(* interval_proj u = 0 for u <= 0 *)
Lemma interval_proj_low u : u <= 0 -> interval_proj u == 0.
Proof.
  intros U. pose proof b0 as B0. unfold interval_proj.
  rewrite (abs_neg u U), (abs_neg (u - b)).
  - ring.
  - setoid_replace (u - b) with (u + - b) by ring. setoid_replace (0 : R) with (0 + 0) by ring.
    apply le_le_plus_le; auto. setoid_replace (- b) with (0 - b) by ring.
    setoid_replace (0 : R) with (b - b) at 2 by ring. apply le_plus_compat. auto.
Qed.

Lemma interval_proj_high u : b <= u -> interval_proj u == b.
Proof.
  intros U. unfold interval_proj. rewrite (abs_pos u (le_trans _ _ _ b0 U)), (abs_pos (u - b)) by (apply sub_nonneg; auto).
  setoid_replace (u + b - (u - b)) with ((1 + 1) * b) by ring. apply inv2_twice.
Qed.

(* the projection onto [-b, b]: sym_proj t = (|t + b| - |t - b|) / 2 lies in [-b, b] and is t on [-b, b] *)
Definition sym_proj t := inv2 * (abs (t + b) - abs (t - b)).

Lemma abs_between u v : - v <= u -> u <= v -> abs u <= v.
Proof.
  intros X0 X1. apply (le_cases 0 u); intros S.
  - rewrite abs_pos; auto.
  - rewrite abs_neg; auto. setoid_replace (- u) with (- u + 0) by ring.
    setoid_replace v with (- u + (v + u)) by ring. apply le_le_plus_le; [apply le_refl|].
    setoid_replace (0 : R) with (- v + v) by ring. setoid_replace (v + u) with (u + v) by ring.
    apply le_plus_compat. auto.
Qed.

Lemma sym_proj_abs t : abs (sym_proj t) <= b.
Proof.
  assert (B2 : 0 <= (1 + 1) * b) by (apply mul_pos_pos; [apply lt_0_2|exact b0]).
  assert (A2 : abs ((1 + 1) * b) == (1 + 1) * b) by (apply abs_pos, B2).
  unfold sym_proj. rewrite abs_mult, (abs_pos inv2) by apply inv2_pos.
  apply (le_trans _ (inv2 * ((1 + 1) * b))); [|rewrite inv2_twice; apply le_refl].
  apply mul_le_compat_pos; [apply inv2_pos|]. apply abs_between.
  - setoid_replace (- ((1 + 1) * b)) with ((abs (t - b) - (1 + 1) * b) - abs (t - b)) by ring.
    apply le_plus_compat.
    setoid_replace (abs (t + b)) with ((abs (t + b) + (1 + 1) * b) - (1 + 1) * b) by ring.
    apply le_plus_compat. setoid_replace (t - b) with ((t + b) + - ((1 + 1) * b)) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp, A2. apply le_refl.
  - setoid_replace ((1 + 1) * b) with ((abs (t - b) + (1 + 1) * b) - abs (t - b)) by ring.
    apply le_plus_compat. setoid_replace (t + b) with ((t - b) + (1 + 1) * b) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). rewrite A2. apply le_refl.
Qed.

Lemma sym_proj_id t : in_interval (- b) b t -> sym_proj t == t.
Proof.
  intros [T0 T1]. unfold sym_proj. rewrite (abs_pos (t + b)), (abs_neg (t - b)).
  - setoid_replace (t + b - - (t - b)) with ((1 + 1) * t) by ring. apply inv2_twice.
  - setoid_replace (0 : R) with (b - b) by ring. apply le_plus_compat. auto.
  - setoid_replace (0 : R) with (- b + b) by ring. apply le_plus_compat. auto.
Qed.

Lemma sym_proj_proper t1 t2 : t1 == t2 -> sym_proj t1 == sym_proj t2.
Proof. intros E. unfold sym_proj. rewrite E. reflexivity. Qed.
End Projection.
End IntervalProjection.
