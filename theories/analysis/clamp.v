(* Clamping a real t to [0, b] (clamp) and to [-b, b] (sclamp): total functions that are
   the identity on the interval, used to extend functions defined on an interval. *)
From Stdlib Require Import QArith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers derivative.

Section Clamping.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring ClRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Section Clamp.
Variables (b : R) (b0 : 0 <= b).

(* clamp b t = (|t| + b - |t - b|) / 2 lies in [0, b], is t on [0, b], 0 for t <= 0 and b for t >= b *)
Definition clamp t := inv2 * (abs t + b - abs (t - b)).

Lemma sub_nonneg u v : u <= v -> 0 <= v - u.
Proof. intros. setoid_replace (0 : R) with (u - u) by ring. apply le_plus_compat. auto. Qed.

Lemma clamp_id t : in_interval 0 b t -> clamp t == t.
Proof.
  intros [T0 T1]. unfold clamp. rewrite (abs_pos t T0), (abs_neg (t - b)).
  - setoid_replace (t + b - - (t - b)) with ((1 + 1) * t) by ring. apply inv2_twice.
  - setoid_replace (0 : R) with (b - b) by ring. apply le_plus_compat. auto.
Qed.

(* clamp u = 0 for u <= 0 *)
Lemma clamp_low u : u <= 0 -> clamp u == 0.
Proof.
  intros U. pose proof b0 as B0. unfold clamp.
  rewrite (abs_neg u U), (abs_neg (u - b)).
  - ring.
  - setoid_replace (u - b) with (u + - b) by ring. setoid_replace (0 : R) with (0 + 0) by ring.
    apply le_le_plus_le; auto. setoid_replace (- b) with (0 - b) by ring.
    setoid_replace (0 : R) with (b - b) at 2 by ring. apply le_plus_compat. auto.
Qed.

Lemma clamp_high u : b <= u -> clamp u == b.
Proof.
  intros U. unfold clamp. rewrite (abs_pos u (le_trans _ _ _ b0 U)), (abs_pos (u - b)) by (apply sub_nonneg; auto).
  setoid_replace (u + b - (u - b)) with ((1 + 1) * b) by ring. apply inv2_twice.
Qed.

(* the symmetric clamp sclamp t = (|t + b| - |t - b|) / 2 lies in [-b, b] and is t on [-b, b] *)
Definition sclamp t := inv2 * (abs (t + b) - abs (t - b)).

Lemma abs_between u v : - v <= u -> u <= v -> abs u <= v.
Proof.
  intros X0 X1. apply (le_cases 0 u); intros S.
  - rewrite abs_pos; auto.
  - rewrite abs_neg; auto. setoid_replace (- u) with (- u + 0) by ring.
    setoid_replace v with (- u + (v + u)) by ring. apply le_le_plus_le; [apply le_refl|].
    setoid_replace (0 : R) with (- v + v) by ring. setoid_replace (v + u) with (u + v) by ring.
    apply le_plus_compat. auto.
Qed.

Lemma sclamp_abs t : abs (sclamp t) <= b.
Proof.
  assert (B2 : 0 <= (1 + 1) * b) by (apply mul_pos_pos; [apply lt_0_2|exact b0]).
  assert (A2 : abs ((1 + 1) * b) == (1 + 1) * b) by (apply abs_pos, B2).
  unfold sclamp. rewrite abs_mult, (abs_pos inv2) by apply inv2_pos.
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

Lemma sclamp_id t : in_interval (- b) b t -> sclamp t == t.
Proof.
  intros [T0 T1]. unfold sclamp. rewrite (abs_pos (t + b)), (abs_neg (t - b)).
  - setoid_replace (t + b - - (t - b)) with ((1 + 1) * t) by ring. apply inv2_twice.
  - setoid_replace (0 : R) with (b - b) by ring. apply le_plus_compat. auto.
  - setoid_replace (0 : R) with (- b + b) by ring. apply le_plus_compat. auto.
Qed.

Lemma sclamp_proper t1 t2 : t1 == t2 -> sclamp t1 == sclamp t2.
Proof. intros E. unfold sclamp. rewrite E. reflexivity. Qed.
End Clamp.
End Clamping.
