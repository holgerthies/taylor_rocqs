(* Finite sums over lists in a commutative semiring, and their order properties for reals. *)
From Stdlib Require Import ZArith QArith Qpower Psatz List Arith Permutation.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean.
Import ListNotations.

Section SemiRingSum.
Context `{A_semiRing : SemiRing}.
Add Ring SRing: (ComSemiRingTheory (A := A)).
Local Open Scope algebra_scope.

(* sum of h over a list *)
Definition lsum {X} (h : X -> A) (l : list X) : A := fold_right (fun x s => h x + s) 0 l.

Lemma lsum_app {X} (h : X -> A) l1 l2 : lsum h (l1 ++ l2) == lsum h l1 + lsum h l2.
Proof. induction l1 as [|x l1 IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma lsum_map {X Y} (h : Y -> A) (m : X -> Y) l : lsum h (map m l) == lsum (fun x => h (m x)) l.
Proof. induction l as [|x l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma lsum_mul_l {X} (h : X -> A) x l : x * lsum h l == lsum (fun y => x * h y) l.
Proof. induction l as [|y l IH]; simpl; [ring | rewrite <- IH; ring]. Qed.

Lemma lsum_list_prod {X Y} (F : X -> A) (G : Y -> A) L1 L2 :
  lsum (fun p => F (fst p) * G (snd p)) (list_prod L1 L2) == lsum F L1 * lsum G L2.
Proof.
  induction L1 as [|x L1 IH]; simpl; [ring|].
  rewrite lsum_app, IH, lsum_map; simpl; rewrite <- lsum_mul_l; ring.
Qed.

Lemma lsum_perm {X} (h : X -> A) l l' : Permutation l l' -> lsum h l == lsum h l'.
Proof.
  induction 1; simpl; [reflexivity|rewrite IHPermutation; reflexivity|ring|].
  rewrite IHPermutation1, IHPermutation2; reflexivity.
Qed.

Lemma lsum_zero {X} (h : X -> A) l : (forall x, In x l -> h x == 0) -> lsum h l == 0.
Proof.
  induction l as [|x l IH]; intros Hz; simpl; [reflexivity|].
  rewrite Hz by (simpl; auto). rewrite IH by (intros y Hy; apply Hz; simpl; auto). ring.
Qed.

Lemma lsum_ext {X} (h h' : X -> A) l : (forall x, In x l -> h x == h' x) -> lsum h l == lsum h' l.
Proof.
  induction l as [|x l IH]; intros E; simpl; [reflexivity|].
  rewrite (E x (or_introl eq_refl)), IH; [reflexivity|intros y Hy; apply E; right; exact Hy].
Qed.

Lemma lsum_flat_map {X Y} (h : Y -> A) (m : X -> list Y) l :
  lsum h (flat_map m l) == lsum (fun x => lsum h (m x)) l.
Proof. induction l as [|x l IH]; simpl; [reflexivity|rewrite lsum_app, IH; reflexivity]. Qed.

Lemma lsum_list_prod_nested {X Y} (h : X * Y -> A) L1 L2 :
  lsum h (list_prod L1 L2) == lsum (fun x => lsum (fun y => h (x, y)) L2) L1.
Proof. induction L1 as [|x L1 IH]; simpl; [reflexivity|rewrite lsum_app, IH, lsum_map; reflexivity]. Qed.

Lemma lsum_swap {X Y} (h : X -> Y -> A) l1 l2 :
  lsum (fun x => lsum (fun y => h x y) l2) l1 == lsum (fun y => lsum (fun x => h x y) l1) l2.
Proof.
  induction l1 as [|x l1 IH]; simpl.
  - induction l2 as [|y l2 IH2]; simpl; [reflexivity|rewrite <- IH2; ring].
  - rewrite IH; clear IH; induction l2 as [|y l2 IH2]; simpl; [ring|rewrite <- IH2; ring].
Qed.
Lemma lsum_filter {X} (h : X -> A) (f : X -> bool) l :
  lsum h l == lsum h (filter f l) + lsum h (filter (fun x => negb (f x)) l).
Proof. induction l as [|x l IH]; simpl; [ring|]; destruct (f x); simpl; rewrite IH; ring. Qed.
End SemiRingSum.

Section ListSum.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.


Lemma lsum_nonneg {X} (h : X -> R) l : (forall x, 0 <= h x) -> 0 <= lsum h l.
Proof.
  intros Hh; induction l as [|x l IH]; simpl; [apply le_refl|].
  rewrite <- (add0 0) at 1; apply le_le_plus_le; auto.
Qed.

Section Remove.
Context {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (h : X -> R).
Hypothesis h_nonneg : forall x, 0 <= h x.

Lemma lsum_remove_le p l : lsum h (remove dec p l) <= lsum h l.
Proof.
  induction l as [|q l IH]; simpl; [apply le_refl|].
  destruct (dec p q) as [->|Hne]; simpl.
  - rewrite <- (add0 (lsum h (remove dec q l))), addC.
    apply le_le_plus_le; auto.
  - apply le_le_plus_le; [apply le_refl|exact IH].
Qed.

Lemma lsum_remove_in p l : In p l -> h p + lsum h (remove dec p l) <= lsum h l.
Proof.
  induction l as [|q l IH]; simpl; [tauto|]; intros Hin.
  destruct (dec p q) as [->|Hne]; simpl.
  - apply le_le_plus_le; [apply le_refl|apply lsum_remove_le].
  - destruct Hin as [->|Hin]; [congruence|].
    setoid_replace (h p + (h q + lsum h (remove dec p l)))
      with (h q + (h p + lsum h (remove dec p l))) by ring.
    apply le_le_plus_le; [apply le_refl|auto].
Qed.

(* a duplicate-free sublist has a smaller sum *)
Lemma lsum_incl P Q : NoDup P -> incl P Q -> lsum h P <= lsum h Q.
Proof.
  revert Q; induction P as [|p P IH]; intros Q HP Hi; simpl.
  - apply lsum_nonneg, h_nonneg.
  - inversion HP as [|? ? Hp HP']; subst.
    eapply le_trans; [|apply (lsum_remove_in p), Hi; left; reflexivity].
    apply le_le_plus_le; [apply le_refl|apply IH; auto].
    intros x Hx; apply in_in_remove; [intros ->; contradiction|apply Hi; right; exact Hx].
Qed.
End Remove.

(* a sum over a product of lists is the product of the sums *)
Definition pair_eq_dec {X Y} (dx : forall a b : X, {a = b} + {a <> b})
  (dy : forall a b : Y, {a = b} + {a <> b}) (p q : X * Y) : {p = q} + {p <> q}.
Proof. decide equality. Defined.

Lemma lsum_le {X} (h h' : X -> R) l : (forall x, In x l -> h x <= h' x) -> lsum h l <= lsum h' l.
Proof.
  induction l as [|x l IH]; intros E; simpl; [apply le_refl|].
  apply le_le_plus_le; [apply E; left; reflexivity|apply IH; intros y Hy; apply E; right; exact Hy].
Qed.

Lemma lsum_inject_Q {X} (c : X -> Q) l :
  lsum (fun x => inject_Q (c x)) l == inject_Q (fold_right (fun x s => c x + s)%Q 0%Q l).
Proof. induction l as [|x l IH]; simpl; [rewrite Q0; reflexivity|rewrite IH, archimedean.Qplus; reflexivity]. Qed.

End ListSum.
