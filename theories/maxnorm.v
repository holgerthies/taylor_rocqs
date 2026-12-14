(* The maximum norm max_i |x_i| on R^d. *)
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

Definition max_norm {d} (x : R^d) : R := fold_right max 0 (map abs (proj1_sig x)).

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

Lemma tuple_nth_list {d} (x : R^d) i : tuple_nth i x 0 = nth i (proj1_sig x) 0.
Proof. destruct x; reflexivity. Qed.

Lemma max_norm_nonneg {d} (x : R^d) : 0 <= max_norm x.
Proof. apply fold_max_nonneg. Qed.

Lemma abs_le_max_norm {d} (x : R^d) i : (i < d)%nat -> abs (x \_ i) <= max_norm x.
Proof.
  intros Hi. apply fold_max_ub. rewrite tuple_nth_list. apply in_map, nth_In.
  destruct x as [l P]; simpl; lia.
Qed.

Lemma max_norm_lub {d} (x : R^d) c : 0 <= c -> (forall i, (i < d)%nat -> abs (x \_ i) <= c) -> max_norm x <= c.
Proof.
  intros C H. apply fold_max_lub; [exact C|]. intros y Y.
  apply in_map_iff in Y. destruct Y as [z [<- Z]].
  destruct (In_nth _ _ 0 Z) as [i [Hi <-]].
  rewrite <- tuple_nth_list. apply H. destruct x as [l P]; simpl in *; lia.
Qed.

#[global] Instance max_norm_proper d : Proper (equiv ==> equiv) (@max_norm d).
Proof.
  intros x y E. apply le_anti_sym; apply max_norm_lub; try apply max_norm_nonneg; intros i Hi.
  - rewrite (tuple_nth_ext2 _ _ 0 0 E i Hi). apply abs_le_max_norm, Hi.
  - rewrite <- (tuple_nth_ext2 _ _ 0 0 E i Hi). apply abs_le_max_norm, Hi.
Qed.

Lemma max_norm_zero {d} (x : R^d) : max_norm x == 0 -> x == 0.
Proof.
  intros N. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite vec0_nth.
  apply abs_zero. apply le_anti_sym; [|apply abs_nonneg].
  apply (le_trans _ _ _ (abs_le_max_norm x i Hi)). rewrite N. apply le_refl.
Qed.

Lemma max_norm_scale {d} a (x : R^d) : max_norm (a ** x) == abs a * max_norm x.
Proof.
  apply le_anti_sym.
  - apply max_norm_lub; [apply mul_pos_pos; [apply abs_nonneg|apply max_norm_nonneg]|].
    intros i Hi. rewrite scalar_mult_spec, abs_mult by auto.
    apply mul_le_compat_pos; [apply abs_nonneg|apply abs_le_max_norm, Hi].
  - unfold max_norm at 1. rewrite fold_max_scale by apply abs_nonneg.
    apply fold_max_lub; [apply max_norm_nonneg|]. intros y Y.
    rewrite map_map in Y. apply in_map_iff in Y. destruct Y as [z [<- Z]].
    destruct (In_nth _ _ 0 Z) as [i [Hi <-]].
    assert (Hd : (i < d)%nat) by (destruct x as [l P]; simpl in *; lia).
    rewrite <- tuple_nth_list, <- abs_mult, <- scalar_mult_spec by auto.
    apply abs_le_max_norm, Hd.
Qed.

Lemma max_norm_triangle {d} (x y : R^d) : max_norm (x + y) <= max_norm x + max_norm y.
Proof.
  apply max_norm_lub.
  - apply (le_trans _ (0 + 0)); [rewrite add0; apply le_refl|].
    apply le_le_plus_le; apply max_norm_nonneg.
  - intros i Hi. rewrite vec_plus_spec by auto.
    apply (le_trans _ _ _ (abs_triangle _ _)).
    apply le_le_plus_le; apply abs_le_max_norm, Hi.
Qed.

Lemma vec_minus_nth {d} (x y : R^d) i : (i < d)%nat -> (x - y) \_ i == x \_ i - y \_ i.
Proof.
  intros Hi. unfold minus. rewrite vec_plus_spec by auto. simpl opp at 1.
  rewrite (tuple_map_nth opp _ i 0 0 Hi). reflexivity.
Qed.
End MaxNorm.
