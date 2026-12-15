(*
   Hurwitz series over an index set J and a commutative semiring A.
   A Hurwitz series is the formal sum  sum_a f(a) x^a / a!,  stored only
   through its coefficient function f : J -> A.  In these coefficients the
   product becomes the divided-power (Hurwitz) product
     (f * g)(a) = sum_{b + c = a} C(a, b) f(b) g(c),
   which needs no division, so it works over any commutative semiring.
*)
From Stdlib Require Import Ring.
From Stdlib Require Import List Arith.
From Stdlib Require Import Setoid.
From Stdlib Require Import Classes.SetoidClass.
Require Import algebra indexset.
Open Scope algebra_scope.

Section Hurwitz.
Context {J : Type} {J_index : IndexSet J}.
Context {A : Type} `{A_semiRing : SemiRing (A := A)}.
Add Ring ARing : (ComSemiRingTheory (A := A)).

Definition hurwitz := J -> A.

#[global] Instance hurwitz_setoid : Setoid hurwitz.
Proof.
  exists (fun f g => forall a, f a == g a).
  constructor; intros f; [reflexivity | intros g Hfg a; symmetry; apply Hfg |].
  intros g h Hfg Hgh a; rewrite Hfg; apply Hgh.
Defined.

Definition hurwitz_mul (f g : hurwitz) : hurwitz :=
  fun a => wsum (splits a) (fun b c => f b * g c).

#[global] Instance hurwitz_rawRing : RawRing (A := hurwitz) := {
  zero := fun _ => 0;
  one := fun a => if idx_eq_dec a idx0 then 1 else 0;
  add := fun f g a => f a + g a;
  mul := hurwitz_mul
}.

Lemma hurwitz_mulC (f g : hurwitz) : hurwitz_mul f g == hurwitz_mul g f.
Proof.
  intros a; unfold hurwitz_mul.
  etransitivity; [apply splits_comm|]; apply wsum_ext; intros; apply mulC.
Qed.

Lemma hurwitz_mulA (f g h : hurwitz) :
  hurwitz_mul (hurwitz_mul f g) h == hurwitz_mul f (hurwitz_mul g h).
Proof.
  intros a; unfold hurwitz_mul.
  transitivity (wsum (splits a) (fun d e => wsum (splits d) (fun b c => f b * g c * h e)));
    [apply wsum_ext; intros; apply wsum_mul_r|].
  etransitivity; [apply (splits_assoc (fun b c e => f b * g c * h e))|].
  apply wsum_ext; intros; rewrite wsum_mul_l; apply wsum_ext; intros; apply mulA.
Qed.

Lemma hurwitz_mul1 (f : hurwitz) : hurwitz_mul f 1 == f.
Proof.
  intros a; unfold hurwitz_mul; simpl.
  etransitivity; [apply splits_comm|].
  transitivity (wsum (splits a) (fun b c => if idx_eq_dec b idx0 then f c else 0));
    [|apply splits_unit].
  apply wsum_ext; intros b c; destruct (idx_eq_dec b idx0); ring.
Qed.

#[global] Instance hurwitz_semiRing : SemiRing (A := hurwitz).
Proof.
  constructor.
  - intros f f' Hf g g' Hg a; simpl; rewrite (Hf a), (Hg a); reflexivity.
  - intros f f' Hf g g' Hg a; simpl; unfold hurwitz_mul.
    apply wsum_ext; intros b c; rewrite (Hf b), (Hg c); reflexivity.
  - intros f g h a; simpl; ring.
  - intros f g a; simpl; ring.
  - intros f a; simpl; ring.
  - apply hurwitz_mulA.
  - apply hurwitz_mulC.
  - intros f a; simpl; unfold hurwitz_mul; apply wsum_zero; intros; apply mul0.
  - apply hurwitz_mul1.
  - intros f g h a; simpl; unfold hurwitz_mul.
    rewrite <- wsum_plus; apply wsum_ext; intros; apply distrL.
Qed.
End Hurwitz.

(* H[J, A]: Hurwitz series over the index set J with coefficients in A *)
Notation "H[ J , A ]" := (@hurwitz J A) (format "H[ J ,  A ]").

(* The partial derivatives of Hurwitz series are shifts:  (d_i f)(a) = f(a + e_i). *)
Section HurwitzDerivative.
Context {J : Type} `{IndexSet J}.
Context {A : Type} `{A_semiRing : SemiRing (A := A)}.
Add Ring ARing2 : (ComSemiRingTheory (A := A)).

Definition hurwitz_pdiff (i : nat) (f : H[J, A]) : H[J, A] :=
  fun a => if Nat.ltb i idx_dim then f (idx_add a (idx_unit i)) else 0.

#[global] Instance hurwitz_pdiffRing : PartialDifferentialRing (A := H[J, A]).
Proof.
  exists hurwitz_pdiff; [intros i; constructor|]; unfold hurwitz_pdiff.
  - intros f g Hfg a; simpl; destruct (Nat.ltb i idx_dim); [apply Hfg|reflexivity].
  - intros f g a; simpl; destruct (Nat.ltb i idx_dim); [reflexivity|ring].
  - intros f g a; simpl; destruct (Nat.ltb i idx_dim) eqn:E.
    + pose proof (proj1 (Nat.ltb_lt _ _) E) as Hi; unfold hurwitz_mul.
      rewrite splits_add_unit by exact Hi; rewrite wsum_plus; reflexivity.
    + unfold hurwitz_mul; rewrite !wsum_zero by (intros; ring); ring.
  - intros a; simpl; destruct (Nat.ltb i idx_dim) eqn:E; [|reflexivity].
    pose proof (proj1 (Nat.ltb_lt _ _) E) as Hi.
    destruct (idx_eq_dec (idx_add a (idx_unit i)) idx0) as [Heq|]; [|reflexivity].
    apply (f_equal degree) in Heq; rewrite degree_add_unit, degree_idx0 in Heq by exact Hi; discriminate.
  - intros i j f a; simpl; destruct (Nat.ltb i idx_dim), (Nat.ltb j idx_dim);
      try reflexivity; rewrite add_unit_comm; reflexivity.
Defined.
End HurwitzDerivative.
