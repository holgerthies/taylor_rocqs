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
Add Ring ERing : (ComSemiRingTheory (A := E)).

Lemma mul_vadd_r (x y z : E) : mul x (vadd y z) == vadd (mul x y) (mul x z).
Proof. rewrite <- !alg_add. ring. Qed.

Lemma mul_vscale_r a (x y : E) : mul x (vscale a y) == vscale a (mul x y).
Proof. rewrite mulC, alg_scale_mul, mulC. reflexivity. Qed.

Lemma mul_vzero_r (x : E) : mul x vzero == vzero.
Proof. rewrite <- alg_zero. ring. Qed.

Lemma mul_vsub_r (x y z : E) : mul x (vsub y z) == vsub (mul x y) (mul x z).
Proof. unfold vsub. rewrite mul_vadd_r, !vopp_scale, mul_vscale_r. reflexivity. Qed.

Lemma mul_vsum_r (x : E) (f : nat -> E) N : mul x (vsum f N) == vsum (fun n => mul x (f n)) N.
Proof.
  induction N as [|N IH]; [apply mul_vzero_r|]. rewrite !vsum_S, mul_vadd_r, IH. reflexivity.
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

(* an action compatible with the multiplication: k (x y) = (k x) y.  Then k x = (k 1) x,
   so iterated actions of several elements commute. *)
Class AlgebraAction (K E : Type) `{K_normed : NormedSpace (CR := CR) K} `{NormedAlgebra E}
  `{K_act : !BoundedAction (CR := CR) K E} := {
  act_mul (k : K) (x y : E) : act k (mul x y) == mul (act k x) y
}.

#[global] Instance scalar_algebra_action {E : Type} `{NormedAlgebra E} : AlgebraAction R E (K_act := scalar_action).
Proof. constructor. intros k x y. simpl. symmetry. apply alg_scale_mul. Qed.

#[global] Instance algebra_algebra_action {E : Type} `{NormedAlgebra E} : AlgebraAction E E (K_act := algebra_action).
Proof. constructor. intros k x y. simpl. symmetry. apply mulA. Qed.

Section AlgebraActionFacts.
Context {K : Type} `{NormedSpace (CR := CR) K}.
Context {E : Type} `{NormedAlgebra E} `{K_act : !BoundedAction (CR := CR) K E} `{!AlgebraAction K E}.
Add Ring ERingA : (ComSemiRingTheory (A := E)).

Lemma act_one (k : K) x : act k x == mul (act k 1) x.
Proof. rewrite <- act_mul. apply act_proper; [reflexivity|ring]. Qed.

Lemma act_pow_one (k : K) n x : act_pow k n x == mul (act_pow k n 1) x.
Proof.
  induction n as [|n IH]; simpl; [ring|].
  rewrite IH, (act_mul k). reflexivity.
Qed.

Lemma act_pow_mul (k : K) n x y : act_pow k n (mul x y) == mul (act_pow k n x) y.
Proof. rewrite act_pow_one, (act_pow_one k n x). ring. Qed.

Lemma act_pow_plus (k : K) m n x : act_pow k (m + n) x == act_pow k m (act_pow k n x).
Proof. induction m as [|m IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma act_pow_mul2 (k : K) m n x y : act_pow k (m + n) (mul x y) == mul (act_pow k m x) (act_pow k n y).
Proof. rewrite act_pow_one, (act_pow_one k m x), (act_pow_one k n y), act_pow_plus, act_pow_one. ring. Qed.

Lemma act_pow_vscale (k : K) n r x : act_pow k n (vscale r x) == vscale r (act_pow k n x).
Proof. rewrite act_pow_one, (act_pow_one k n x), mul_vscale_r. reflexivity. Qed.

Lemma act_pow_vadd (k : K) n x y : act_pow k n (vadd x y) == vadd (act_pow k n x) (act_pow k n y).
Proof. rewrite act_pow_one, (act_pow_one k n x), (act_pow_one k n y), mul_vadd_r. reflexivity. Qed.

Lemma act_pow_vzero (k : K) n : act_pow k n vzero == vzero.
Proof. rewrite act_pow_one. apply mul_vzero_r. Qed.

Lemma act_pow_vsum (k : K) n (f : nat -> E) N : act_pow k n (vsum f N) == vsum (fun j => act_pow k n (f j)) N.
Proof.
  induction N as [|N IH]; [apply act_pow_vzero|]. rewrite !vsum_S, act_pow_vadd, IH. reflexivity.
Qed.
End AlgebraActionFacts.
End NormedAlgebra.
