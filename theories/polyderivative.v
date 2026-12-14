(* Small facts about derivatives and partial derivatives of polynomials. *)
From Stdlib Require Import QArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial derivative.

Section PolyDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

Lemma is_derivative_real_ext f f' g g' a b : (forall x, f x == g x) -> (forall x, f' x == g' x) ->
  is_derivative_real f f' a b -> is_derivative_real g g' a b.
Proof.
  intros Ef Ef' D eps Heps. destruct (D eps Heps) as [del [Hd S]]. exists del. split; [exact Hd|].
  intros x y Hx Hy Hr. rewrite <- !Ef, <- Ef'. apply S; auto.
Qed.

(* poly_comp_diff0/1 are stated with the class operation D[i] *)
Lemma pdiff_var1 m n : (n < m)%nat -> poly_pdiff n (poly_comp1 (m := m) n) == (1 : @mpoly R m).
Proof. exact (poly_comp_diff1 n). Qed.

Lemma pdiff_var0 m i n : i <> n -> poly_pdiff i (poly_comp1 (m := m) n) == (0 : @mpoly R m).
Proof. exact (poly_comp_diff0 i n). Qed.
End PolyDerivative.
