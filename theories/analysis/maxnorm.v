(* Maxima of finitely many reals, for the maximum norm on E^d (normedspace.v). *)
From Stdlib Require Import QArith Arith Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals Reals.Abstract.ConstructiveMinMax.
Require Import algebra archimedean tuple.

Section MaxNorm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Lemma fold_max_nonneg (l : list R) : 0 <= fold_right max 0 l.
Proof. induction l; simpl; [apply le_refl|]. apply (le_trans _ _ _ IHl), max_le_right. Qed.

Lemma fold_max_ub (l : list R) y : In y l -> y <= fold_right max 0 l.
Proof.
  induction l as [|a l IH]; simpl; [tauto|]. intros [<-|I].
  - apply max_le_left.
  - apply (le_trans _ _ _ (IH I)), max_le_right.
Qed.

Lemma fold_max_lub (l : list R) c : 0 <= c -> (forall y, In y l -> y <= c) -> fold_right max 0 l <= c.
Proof.
  intros C. induction l as [|a l IH]; simpl; intros H; [exact C|].
  apply max_lub; [apply H; left; reflexivity|apply IH; intros; apply H; right; auto].
Qed.

Lemma fold_max_scale (l : list R) c : 0 <= c -> c * fold_right max 0 l == fold_right max 0 (map (mul c) l).
Proof.
  intros C. induction l as [|a l IH]; simpl; [ring|].
  rewrite <- IH. apply req_iff. symmetry. apply CRmax_mult. exact C.
Qed.

Lemma tuple_nth_list {d A} (x : A^d) i dflt : tuple_nth i x dflt = nth i (proj1_sig x) dflt.
Proof. destruct x; reflexivity. Qed.
End MaxNorm.
