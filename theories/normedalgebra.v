(* Commutative normed algebras: a commutative semiring and a normed space over the reals
   with the same addition and zero, a bilinear multiplication and a submultiplicative norm.
   Instances: R and R^d with the componentwise product and the maximum norm. *)
From Stdlib Require Import QArith Arith Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple maxnorm normedspace.

Section NormedAlgebra.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Class NormedAlgebra (E : Type) `{E_setoid : Setoid E} `{E_rawRing : @RawRing E E_setoid}
  `{E_semiRing : @SemiRing E E_setoid E_rawRing}
  `{E_vs : @VectorSpace CR E E_setoid} `{E_normed : @NormedSpace CR E E_setoid E_vs} := {
  alg_add x y : add x y == vadd x y;
  alg_zero : zero == vzero;
  alg_scale_mul a x y : mul (vscale a x) y == vscale a (mul x y);
  norm_mul x y : `|mul x y| <= `|x| * `|y|
}.

Section AlgebraFacts.
Context {E : Type} `{NormedAlgebra E}.

(* n x = (n 1) x: the semiring's multiples are scalar multiples *)
Lemma ntimes_vscale n (x : E) : ntimes n x == vscale (ntimes n 1) x.
Proof.
  induction n as [|n IH]; simpl.
  - rewrite alg_zero. symmetry. apply vscale_zero.
  - rewrite alg_add, IH, vscale_addl, vscale1. reflexivity.
Qed.
End AlgebraFacts.

(* R with the absolute value *)
#[global] Instance normed_algebra_R : NormedAlgebra R.
Proof.
  constructor; intros; try reflexivity.
  - simpl. ring.
  - simpl. rewrite abs_mult. apply le_refl.
Defined.

(* R^d with the componentwise product and the maximum norm *)
#[global] Instance normed_algebra_Rd d : NormedAlgebra (R^d).
Proof.
  constructor; intros; try reflexivity.
  - apply (tuple_nth_ext' _ _ 0 0); intros i Hi. simpl vscale.
    rewrite vec_mult_spec, !scalar_mult_spec, vec_mult_spec by auto. ring.
  - simpl norm. apply max_norm_lub; [apply mul_pos_pos; apply max_norm_nonneg|].
    intros i Hi. rewrite vec_mult_spec, abs_mult by auto.
    apply mul_le_le_compat_pos; try apply abs_nonneg; apply abs_le_max_norm; auto.
Defined.

(* a normed algebra acts on itself by multiplication *)
#[global] Instance algebra_action {E : Type} `{NormedAlgebra E} : BoundedAction E E.
Proof. refine {| act := mul |}. apply norm_mul. Defined.
End NormedAlgebra.
