(* Derivatives of functions R -> R on an interval [a, b] (uniform differentiability,
   Bishop): f' is the derivative of f if for every rational eps > 0 there is a rational
   delta > 0 such that for x, y in [a, b] with |y - x| <= delta
     |f y - f x - f' x (y - x)| <= eps |y - x|.
   Derivatives are never computed, so this is a proposition. *)
From Stdlib Require Import QArith Qminmax Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple maxnorm normedspace.

Section Derivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Definition in_interval (a b x : R) := a <= x /\ x <= b.

(* the estimate for one eps and delta *)
Definition deriv_bound (f f' : R -> R) (a b : R) (eps delta : Q) : Prop :=
  forall x y, in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
    abs (f y - f x - f' x * (y - x)) <= inject_Q eps * abs (y - x).

Definition is_derivative_real (f f' : R -> R) (a b : R) : Prop :=
  forall eps, Qlt 0%Q eps -> exists delta, Qlt 0%Q delta /\ deriv_bound f f' a b eps delta.

Lemma inject_Q_nonneg' q : QArith_base.Qle 0%Q q -> 0 <= inject_Q q.
Proof. intros. rewrite <- Q0. apply archimedean.Qle. auto. Qed.

Lemma half_pos eps : Qlt 0%Q eps -> Qlt 0%Q (eps / 2)%Q.
Proof. intros. unfold Qdiv. apply Qmult_lt_0_compat; [assumption|reflexivity]. Qed.

Lemma inject_Q_half eps : inject_Q eps == inject_Q (eps / 2)%Q + inject_Q (eps / 2)%Q.
Proof.
  rewrite <- archimedean.Qplus. apply injectQ_proper. unfold SetoidClass.equiv. simpl. field.
Qed.

(* the error term is 0 *)
Lemma deriv_exact f f' a b :
  (forall x y, f y - f x - f' x * (y - x) == 0) -> is_derivative_real f f' a b.
Proof.
  intros E eps Heps. exists 1%Q. split; [reflexivity|].
  intros x y _ _ _. rewrite E, (proj2 (abs_zero 0)) by reflexivity.
  apply mul_pos_pos; [apply inject_Q_nonneg', Qlt_le_weak; auto|apply abs_nonneg].
Qed.

(* a derivative on [a, b] is a derivative on every subinterval *)
Lemma deriv_restrict f f' a b a' b' : a <= a' -> b' <= b -> is_derivative_real f f' a b -> is_derivative_real f f' a' b'.
Proof.
  intros A1 B1 D eps He. destruct (D eps He) as [del [Hd S]]. exists del. split; [exact Hd|].
  intros x y [X0 X1] [Y0 Y1] Hxy. apply S; auto; split; eapply le_trans; eauto.
Qed.

Lemma deriv_const c a b : is_derivative_real (fun _ => c) (fun _ => 0) a b.
Proof. apply deriv_exact. intros. ring. Qed.

Lemma deriv_add f f' g g' a b : is_derivative_real f f' a b -> is_derivative_real g g' a b ->
  is_derivative_real (fun x => f x + g x) (fun x => f' x + g' x) a b.
Proof.
  intros Df Dg eps Heps.
  destruct (Df _ (half_pos eps Heps)) as [d1 [H1 S1]]. destruct (Dg _ (half_pos eps Heps)) as [d2 [H2 S2]].
  exists (Qmin d1 d2). split; [apply Q.min_glb_lt; auto|].
  - intros x y Hx Hy Hd.
    assert (E1 : abs (f y - f x - f' x * (y - x)) <= inject_Q (eps / 2)%Q * abs (y - x)).
    { apply S1; auto. apply (le_trans _ _ _ Hd). apply archimedean.Qle. apply Q.le_min_l. }
    assert (E2 : abs (g y - g x - g' x * (y - x)) <= inject_Q (eps / 2)%Q * abs (y - x)).
    { apply S2; auto. apply (le_trans _ _ _ Hd). apply archimedean.Qle. apply Q.le_min_r. }
    setoid_replace (f y + g y - (f x + g x) - (f' x + g' x) * (y - x))
      with ((f y - f x - f' x * (y - x)) + (g y - g x - g' x * (y - x))) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)).
    apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ E1 E2)).
    rewrite (inject_Q_half eps).
    setoid_replace ((inject_Q (eps / 2)%Q + inject_Q (eps / 2)%Q) * abs (y - x))
      with (inject_Q (eps / 2)%Q * abs (y - x) + inject_Q (eps / 2)%Q * abs (y - x)) by ring.
    apply le_refl.
Qed.

(* derivatives of functions from R to a normed space E *)
Definition is_derivative {E} `{NormedSpace (CR := CR) E} (f f' : R -> E) (a b : R) : Prop :=
  forall eps, Qlt 0%Q eps -> exists delta, Qlt 0%Q delta /\
    forall x y, in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q delta ->
      `|vsub (vsub (f y) (f x)) (vscale (y - x) (f' x))| <= inject_Q eps * abs (y - x).

(* finitely many deltas have a common lower bound *)
Lemma common_delta (P : nat -> Q -> Prop) d :
  (forall i q q', Qlt 0%Q q' -> QArith_base.Qle q' q -> P i q -> P i q') ->
  (forall i, (i < d)%nat -> exists q, Qlt 0%Q q /\ P i q) ->
  exists q, Qlt 0%Q q /\ forall i, (i < d)%nat -> P i q.
Proof.
  intros Mono. induction d as [|d IH]; intros H.
  - exists 1%Q. split; [reflexivity|intros; lia].
  - destruct IH as [q [Q HQ]]; [intros i Hi; apply H; lia|].
    destruct (H d ltac:(lia)) as [q' [Q' HQ']].
    exists (Qmin q q'). split; [apply Q.min_glb_lt; auto|].
    intros i Hi. destruct (PeanoNat.Nat.eq_dec i d) as [->|N].
    + apply (Mono _ q'); auto; [apply Q.min_glb_lt; auto|apply Q.le_min_r].
    + apply (Mono _ q); auto; [apply Q.min_glb_lt; auto|apply Q.le_min_l|apply HQ; lia].
Qed.

(* on R^d with the maximum norm, the derivative is componentwise *)
Lemma is_derivative_components {d} (f f' : R -> R^d) a b :
  is_derivative f f' a b <->
  forall i, (i < d)%nat -> is_derivative_real (fun t => (f t) \_ i) (fun t => (f' t) \_ i) a b.
Proof.
  assert (C : forall x y i, (i < d)%nat ->
    (vsub (vsub (f y) (f x)) (vscale (y - x) (f' x))) \_ i == (f y) \_ i - (f x) \_ i - (f' x) \_ i * (y - x)).
  { intros x y i Hi. rewrite !vsub_nth by auto. simpl vscale. rewrite scalar_mult_spec by auto. ring. }
  split.
  - intros D i Hi eps E. destruct (D eps E) as [delta [Dl B]]. exists delta. split; auto.
    intros x y X Y XY. rewrite <- C by auto.
    apply (le_trans _ _ _ (abs_le_max_norm _ i Hi)). apply B; auto.
  - intros D eps E.
    destruct (common_delta (fun i delta => deriv_bound (fun t => (f t) \_ i) (fun t => (f' t) \_ i) a b eps delta) d)
      as [delta [Dl B]].
    + intros i q q' _ Le Bq x y X Y XY. apply Bq; auto.
      apply (le_trans _ _ _ XY). apply archimedean.Qle, Le.
    + intros i Hi. apply D; auto.
    + exists delta. split; auto. intros x y X Y XY.
      apply max_norm_lub; [apply mul_pos_pos; [apply inject_Q_nonneg'; apply Qlt_le_weak; auto|apply abs_nonneg]|].
      intros i Hi. rewrite C by auto. apply B; auto.
Qed.

Lemma is_derivative_restrict {E} `{NormedSpace (CR := CR) E} (f f' : R -> E) a b a' b' :
  a <= a' -> b' <= b -> is_derivative f f' a b -> is_derivative f f' a' b'.
Proof.
  intros A1 B1 D eps Eps. destruct (D eps Eps) as [delta [Dl B]]. exists delta. split; auto.
  intros x y [X0 X1] [Y0 Y1] XY. apply B; auto; split;
    solve [apply (le_trans _ _ _ A1); auto|apply (le_trans _ b'); auto].
Qed.

Lemma is_derivative_vadd_const {E} `{NormedSpace (CR := CR) E} (c : E) (f f' : R -> E) a b :
  is_derivative f f' a b -> is_derivative (fun t => vadd c (f t)) f' a b.
Proof.
  intros D eps Eps. destruct (D eps Eps) as [delta [Dl B]]. exists delta. split; auto.
  intros x y X Y XY. cbv beta. rewrite vsub_vadd, vsub_diag, vadd0_l. apply B; auto.
Qed.

Lemma is_derivative_ext {E} `{NormedSpace (CR := CR) E} (f f' g' : R -> E) a b :
  (forall t, f' t == g' t) -> is_derivative f f' a b -> is_derivative f g' a b.
Proof.
  intros FG D eps Eps. destruct (D eps Eps) as [delta [Dl B]]. exists delta. split; auto.
  intros x y X Y XY. unfold vsub. rewrite <- (FG x). apply B; auto.
Qed.

(* on R itself, with norm abs, it is the derivative of functions R -> R *)
Lemma is_derivative_iff_real (f f' : R -> R) a b : is_derivative f f' a b <-> is_derivative_real f f' a b.
Proof.
  assert (C : forall x y, `|vsub (vsub (f y) (f x)) (vscale (y - x) (f' x))| == abs (f y - f x - f' x * (y - x))).
  { intros x y. cbn. apply abs_proper. ring. }
  split; intros D eps Eps; destruct (D eps Eps) as [delta [Dl B]]; exists delta; split; auto;
    intros x y X Y XY; [rewrite <- C|rewrite C]; apply B; auto.
Qed.
End Derivative.
