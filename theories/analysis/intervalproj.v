(* The projection of a real t onto [0, b] (interval_proj) and onto [-b, b] (sym_proj):
   total functions that are the identity on the interval, used to extend functions
   defined on an interval. *)
From Stdlib Require Import QArith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers derivative.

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
