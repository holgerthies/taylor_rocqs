(* The class of compositional differential algebras (composition with the chain rule),
   its general theory and the polynomial instance.  Moved here from algebra.v and
   polynomial.v: only the legacy development uses it. *)
From Stdlib Require Import Psatz List ZArith Setoid SetoidList Classes.SetoidClass.
Import ListNotations.
From TR Require Import tuple algebra combinatorics polynomial.
From TRLegacy Require Import algebralemmas.
Open Scope algebra_scope.

Section Composition.
Context `{SemiRing}.
End Composition.

Section PartialDiffAlgebra.

Context {A : nat -> Type} `{forall (n : nat), (Setoid (A n)) }  `{forall (n : nat), (RawRing (A:=(A n))) } `{forall (n : nat), (SemiRing (A:=(A n))) }  `{forall (n : nat), (PartialDifferentialRing (A:=(A n))) }.

Class CompositionalDiffAlgebra := {
    composition : forall {m n}, A m -> (A (S n))^m ->  (A (S n));
    comp1 {m} (n : nat) : A m;
    (* composition_id {m n} i (x : (A (S n))^m) : composition (comp1 i) x == tuple_nth i x 0; *)
    composition_plus_comp : forall {m n} x y (z :(A (S n))^m) , composition (x+y) z == (composition x z) + (composition y z);
    composition_mult_comp : forall {m n} x y (z :(A (S n))^m) , composition (x*y) z == (composition x z) * (composition y z);
    pdiff_chain : forall {m n d} (x : A m) (y : (A (S n))^m), D[d] (composition x y) == (sum (fun i => (pdiff d (tuple_nth i y zero)) * composition (pdiff i x) y) m);
    composition_proper {m n}:: Proper (equiv ==> equiv ==> equiv) (@composition m n);
    diff_id_same {d} i : i<d ->  D[i] (comp1 (m:=d) i) == 1;
    diff_id_distinct {d} i j : (i <> j)%nat -> D[i] (comp1 (m:=d) j) == 0
  }.



End PartialDiffAlgebra.


Infix "\o1" := composition (at level 2).

Section PartialDiffAlgebraTheory.

Context `{CompositionalDiffAlgebra} .
Lemma composition_sum_comp {m n} (f : nat -> A m) (g : (A (S n))^m) i : (sum f (S i)) \o1 g == (sum (fun i => (f i) \o1 g) (S i)). 
Proof.
  induction i.
  unfold sum; simpl.
  unfold sum;simpl;rewrite !add0;reflexivity.
  rewrite !(sum_S _ (S i)).
  rewrite composition_plus_comp.
  rewrite IHi.
  reflexivity.
Qed.
Definition multi_composition {n m r} (ps : (A n)^r) (qs : (A (S m))^n) : (A (S m))^r.
Proof.
  induction r.
  apply nil_tuple.
  destruct (destruct_tuple ps) as [hd [tl P]].
  apply (tuple_cons (hd \o1 qs) (IHr tl)).
Defined.


Lemma tuple_nth_multicomposition {n m r} i d (ps : (A n)^r) (qs : (A (S m))^n) : (i < r)%nat -> tuple_nth i (multi_composition ps qs) d = (tuple_nth i ps 0) \o1 qs.
Proof.
   revert i.
  induction r;intros; try lia.
  simpl.
  destruct (destruct_tuple ps) as [hd [tl P]].
  destruct ps.
  destruct i.
  rewrite tuple_nth_cons_hd.
  simpl in *.
  rewrite P;auto.
  rewrite tuple_nth_cons_tl.
  rewrite IHr; try lia.
  simpl in *.
  rewrite P.
  destruct tl; simpl;auto.
Qed.


Lemma multi_composition_sum_comp {m n r} (f : nat -> (A n)^r) (g : (A (S m))^n) i : multi_composition (sum f (S i)) g == (sum (fun i => (multi_composition (f i)  g)) (S i)). 
Proof.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  rewrite tuple_nth_multicomposition;auto.
  rewrite !tuple_nth_sum;auto.
  rewrite composition_sum_comp.
  apply sum_ext.
  intros.
  rewrite tuple_nth_multicomposition;auto.
  reflexivity.
Qed.
Lemma multicomposition_chain_rule {n m r} (f : (A n)^r) (g : (A (S m))^n) i : D[i] (multi_composition f g) == (sum (fun k => (D[i] (tuple_nth k g zero)) ** (multi_composition (D[k] f) g)) n).
Proof.
  intros.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  simpl.
  rewrite pdiff_tuple_nth;auto.
  rewrite tuple_nth_multicomposition;auto.
  rewrite pdiff_chain.
  rewrite tuple_nth_sum;auto.
  apply sum_ext; intros.
  rewrite scalar_mult_spec;auto.
  rewrite tuple_nth_multicomposition;auto.
  rewrite pdiff_tuple_nth;auto.
  reflexivity.
Qed.

Definition id (d : nat) : (A d)^d := proj1_sig (seq_to_tuple (comp1 (m:=d)) d (def:=0)).

Lemma id_nth {d} i: i < d -> tuple_nth i (id d) 0 = comp1 i.  
Proof.
  intros.
  unfold id.
  destruct (seq_to_tuple (comp1 (m:=d)) d (def := 0)).
  simpl.
  rewrite e;auto;reflexivity.
Qed.

  (* Lemma id_spec {d} (f : (A 1)^d) : (multi_composition (id d) f) == f. *)
  (* Proof. *)
  (*   apply (tuple_nth_ext' _ _ 0 0). *)
  (*   intros. *)
  (*   rewrite tuple_nth_multicomposition;auto. *)
  (*   rewrite id_nth;auto. *)
  (*   rewrite composition_id. *)
  (*   reflexivity. *)
  (* Qed. *)

End PartialDiffAlgebraTheory.


Infix "\o" := multi_composition (at level 2).

Section PolynomialComposition.
Context `{SemiRing}.
Add Ring ARing: ComSemiRingTheory.

Definition mpoly_comp'  {n m} := mpoly_composition (n := n) (m := (S m)).

#[global] Instance mpoly_comp_diff_algebra : CompositionalDiffAlgebra (A := (@mpoly A) ).
Proof.
exists @mpoly_comp' (@poly_comp1 A _ _);unfold mpoly_comp'.
 (* - intros; apply poly_comp1_composition. *)
 - intros;apply poly_composition_plus_comp.
 - intros;apply poly_composition_mult_comp.
 - intros;apply mpoly_pdiff_chain.
 - intros;  apply mpoly_composition_proper.
 - intros.
   apply poly_comp_diff1;auto.
 - intros. apply poly_comp_diff0;auto.
Defined.

Definition shift_mpoly_fun {d e} (p : (@mpoly A (S d))^e ) : (@mpoly A (S d + S d))^e.
Proof.
 destruct (seq_to_tuple (def := 0) (fun i => (poly_comp1  (m:=(S d+ S d)) i) + poly_comp1 (m := S d + S d ) (S d + i)) (S d)). 
 apply (p \o x).
Defined.
End PolynomialComposition.
