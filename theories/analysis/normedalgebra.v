(* Commutative normed algebras: a commutative semiring and a normed space over the reals
   with the same addition and zero, a bilinear multiplication and a submultiplicative norm.
   Instances: R, and E^d for a normed algebra E with the componentwise product and the
   maximum norm. *)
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

(* E^d with the componentwise product and the maximum norm *)
#[global] Instance normed_algebra_tuple {E : Type} `{NormedAlgebra E} d : NormedAlgebra (E^d).
Proof.
  constructor; intros.
  - apply (tuple_nth_ext' _ _ 0 0); intros i Hi. rewrite vec_plus_spec by auto.
    rewrite (tuple_nth_default (vadd x y) i 0 vzero Hi), vadd_nth by exact Hi.
    rewrite (tuple_nth_default x i vzero 0 Hi), (tuple_nth_default y i vzero 0 Hi). apply alg_add.
  - apply (tuple_nth_ext' _ _ 0 0); intros i Hi. rewrite vec0_nth.
    rewrite (tuple_nth_default (vzero : E^d) i 0 vzero Hi), vzero_nth by exact Hi. apply alg_zero.
  - apply (tuple_nth_ext' _ _ 0 0); intros i Hi.
    rewrite vec_mult_spec by auto.
    rewrite (tuple_nth_default (vscale a x) i 0 vzero Hi), (tuple_nth_default (vscale a (x * y)) i 0 vzero Hi), !vscale_nth by exact Hi.
    rewrite (tuple_nth_default x i vzero 0 Hi), (tuple_nth_default (x * y) i vzero 0 Hi), vec_mult_spec by exact Hi.
    apply alg_scale_mul.
  - apply max_norm_lub; [apply mul_pos_pos; apply max_norm_nonneg|].
    intros i Hi. rewrite (tuple_nth_default (x * y) i vzero 0 Hi).
    pose proof (norm_le_max_norm (CR := CR) x i Hi) as Nx. pose proof (norm_le_max_norm (CR := CR) y i Hi) as Ny.
    rewrite (tuple_nth_default x i vzero 0 Hi) in Nx. rewrite (tuple_nth_default y i vzero 0 Hi) in Ny.
    rewrite vec_mult_spec by exact Hi.
    apply (le_trans _ _ _ (norm_mul _ _)).
    apply mul_le_le_compat_pos; try apply norm_nonneg; [exact Nx|exact Ny].
Defined.

(* Normed modules: a normed algebra A acting on a normed space E bilinearly, associatively
   and unitally with |a e| <= |a| |e|; with E complete, a Banach A-module.  Instances: R acts
   on every normed space by scalar multiplication, a normed algebra acts on itself by
   multiplication. *)
Class NormedModule (A E : Type) `{A_alg : NormedAlgebra A} `{E_normed : NormedSpace (CR := CR) E} := {
  act : A -> E -> E;
  act_proper :: Proper (equiv ==> equiv ==> equiv) act;
  act_vadd_l a b x : act (vadd a b) x == vadd (act a x) (act b x);
  act_vadd_r a x y : act a (vadd x y) == vadd (act a x) (act a y);
  act_vscale_l r a x : act (vscale r a) x == vscale r (act a x);
  act_mul a b x : act (mul a b) x == act a (act b x);
  act_one x : act 1 x == x;
  norm_act a x : `|act a x| <= `|a| * `|x|
}.

#[global] Instance scalar_module {E : Type} `{NormedSpace (CR := CR) E} : NormedModule R E.
Proof.
  refine {| act := vscale |}; intros.
  - apply vscale_addl.
  - apply vscale_addr.
  - apply vscale_mul.
  - apply vscale_mul.
  - apply vscale1.
  - rewrite norm_scale. apply le_refl.
Defined.

Section AlgebraModule.
Context {E : Type} `{NormedAlgebra E}.
Add Ring ERingM : (ComSemiRingTheory (A := E)).

#[global] Instance algebra_module : NormedModule E E.
Proof.
  refine {| act := mul |}; intros.
  - rewrite <- !alg_add. ring.
  - apply mul_vadd_r.
  - apply alg_scale_mul.
  - ring.
  - ring.
  - apply norm_mul.
Defined.
End AlgebraModule.

(* A acts on E^d componentwise *)
Section TupleModule.
Context {A E : Type} `{NormedAlgebra A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.

Lemma act_nth {d} a (x : E^d) i : (i < d)%nat -> tuple_nth i (tuple_map (act a) x) vzero = act a (tuple_nth i x vzero).
Proof. apply tuple_map_nth. Qed.

#[global] Instance tuple_module d : NormedModule A (E^d).
Proof.
  refine {| act a := tuple_map (act a) |}.
  - intros a a' Ea x x' Ex. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    rewrite !act_nth by exact Hi. rewrite Ea, (tuple_nth_ext2 _ _ vzero vzero Ex i Hi). reflexivity.
  - intros a b x. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    rewrite vadd_nth, !act_nth by exact Hi. apply act_vadd_l.
  - intros a x y. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    rewrite act_nth, !vadd_nth, !act_nth by exact Hi. apply act_vadd_r.
  - intros r a x. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    rewrite vscale_nth, !act_nth by exact Hi. apply act_vscale_l.
  - intros a b x. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    rewrite !act_nth by exact Hi. apply act_mul.
  - intros x. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    rewrite act_nth by exact Hi. apply act_one.
  - intros a x. apply max_norm_lub; [apply mul_pos_pos; [apply norm_nonneg|apply max_norm_nonneg]|].
    intros i Hi. rewrite act_nth by exact Hi.
    apply (le_trans _ _ _ (norm_act _ _)). apply mul_le_compat_pos; [apply norm_nonneg|apply norm_le_max_norm, Hi].
Defined.
End TupleModule.

Section ModuleFacts.
Context {A E : Type} `{NormedAlgebra A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.
Add Ring ARingM : (ComSemiRingTheory (A := A)).

Lemma act_vscale_r a r (x : E) : act a (vscale r x) == vscale r (act a x).
Proof.
  transitivity (act a (act (vscale r 1) x)).
  - apply act_proper; [reflexivity|]. rewrite act_vscale_l, act_one. reflexivity.
  - rewrite <- act_mul, mul_vscale_r, <- act_vscale_l. apply act_proper; [|reflexivity].
    apply vscale_proper; [reflexivity|ring].
Qed.

Lemma act_vzero_r a : act a (vzero : E) == vzero.
Proof.
  transitivity (act a (vscale 0 (vzero : E))); [apply act_proper; [reflexivity|symmetry; apply vscale_zero]|].
  rewrite act_vscale_r. apply vscale_zero.
Qed.

Lemma act_vopp_l a (x : E) : act (vopp a) x == vopp (act a x).
Proof. rewrite !vopp_scale. apply act_vscale_l. Qed.

Lemma act_vopp_r a (x : E) : act a (vopp x) == vopp (act a x).
Proof. rewrite !vopp_scale. apply act_vscale_r. Qed.

Lemma act_vsub_l a b (x : E) : act (vsub a b) x == vsub (act a x) (act b x).
Proof. unfold vsub. rewrite act_vadd_l, act_vopp_l. reflexivity. Qed.

Lemma act_vsub_r a (x y : E) : act a (vsub x y) == vsub (act a x) (act a y).
Proof. unfold vsub. rewrite act_vadd_r, act_vopp_r. reflexivity. Qed.

Lemma act_comm a b (x : E) : act a (act b x) == act b (act a x).
Proof. rewrite <- !act_mul. apply act_proper; [apply mulC|reflexivity]. Qed.

Lemma act_vsum_r a (f : nat -> E) N : act a (vsum f N) == vsum (fun n => act a (f n)) N.
Proof.
  induction N as [|N IH]; [apply act_vzero_r|]. rewrite !vsum_S, act_vadd_r, IH. reflexivity.
Qed.

(* splitting an approximation of a difference quotient *)
Lemma act_approx (P Q C P' Q' C' : E) h :
  vsub (vsub P Q) (act h C) ==
  vadd (vsub (vsub (vsub P P') (vsub Q Q')) (act h (vsub C C'))) (vsub (vsub P' Q') (act h C')).
Proof.
  transitivity (vsub (vsub (vadd (vsub P P') P') (vadd (vsub Q Q') Q')) (act h (vadd (vsub C C') C'))).
  { rewrite <- !vadd_vsub; reflexivity. }
  rewrite act_vadd_r, !vsub_vadd; reflexivity.
Qed.

(* x^k y = x (x ... (x y)) *)
Fixpoint act_pow (x : A) (k : nat) (y : E) : E :=
  match k with O => y | S k => act x (act_pow x k y) end.

Lemma act_pow_bound x k y s : 0 <= s -> `|x| <= s -> `|act_pow x k y| <= npow s k * `|y|.
Proof.
  intros S0 Hx; induction k as [|k IH]; simpl.
  - rewrite mulC, mul1; apply le_refl.
  - apply (le_trans _ _ _ (norm_act _ _)). rewrite mulA.
    apply mul_le_le_compat_pos; [apply norm_nonneg|apply norm_nonneg|exact Hx|exact IH].
Qed.

Lemma act_pow_proper x k y y' : y == y' -> act_pow x k y == act_pow x k y'.
Proof. intros Ey. induction k as [|k IH]; simpl; [exact Ey|]. rewrite IH. reflexivity. Qed.

#[global] Instance act_pow_setoid x k : Proper (equiv ==> equiv) (act_pow x k).
Proof. intros y y' Ey. apply act_pow_proper, Ey. Qed.

Lemma act_pow_proper_k x x' k y : x == x' -> act_pow x k y == act_pow x' k y.
Proof. intros Ex. induction k as [|k IH]; simpl; [reflexivity|]. rewrite IH, Ex. reflexivity. Qed.

Lemma act_pow_plus x m n y : act_pow x (m + n) y == act_pow x m (act_pow x n y).
Proof. induction m as [|m IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma act_pow_vscale x n r y : act_pow x n (vscale r y) == vscale r (act_pow x n y).
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply act_vscale_r. Qed.

Lemma act_pow_vadd x n y z : act_pow x n (vadd y z) == vadd (act_pow x n y) (act_pow x n z).
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply act_vadd_r. Qed.

Lemma act_pow_vzero x n : act_pow x n vzero == vzero.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply act_vzero_r. Qed.

Lemma act_pow_vsum x n (f : nat -> E) N : act_pow x n (vsum f N) == vsum (fun j => act_pow x n (f j)) N.
Proof.
  induction N as [|N IH]; [apply act_pow_vzero|]. rewrite !vsum_S, act_pow_vadd, IH. reflexivity.
Qed.
End ModuleFacts.

(* real scalars act by scalar multiplication *)
Lemma act_pow_real {E : Type} `{NormedSpace (CR := CR) E} (t : R) n (y : E) :
  act_pow (NormedModule0 := scalar_module) t n y == vscale (npow t n) y.
Proof.
  induction n as [|n IH]; simpl; [symmetry; apply vscale1|].
  change (vscale t (act_pow (NormedModule0 := scalar_module) t n y) == vscale (t * npow t n) y).
  rewrite IH, vscale_mul; reflexivity.
Qed.

(* a module over A that is an algebra, with a (x y) = (a x) y.  Then a x = (a 1) x, so the
   actions of several elements commute. *)
Class AlgebraModule (A E : Type) `{A_alg : NormedAlgebra A} `{E_alg : NormedAlgebra E}
  `{A_mod : !NormedModule A E} := {
  act_mul_r (a : A) (x y : E) : act a (mul x y) == mul (act a x) y
}.

#[global] Instance scalar_algebra_module {E : Type} `{NormedAlgebra E} : AlgebraModule R E (A_mod := scalar_module).
Proof. constructor. intros k x y. simpl. symmetry. apply alg_scale_mul. Qed.

#[global] Instance algebra_algebra_module {E : Type} `{NormedAlgebra E} : AlgebraModule E E (A_mod := algebra_module).
Proof. constructor. intros k x y. simpl. symmetry. apply mulA. Qed.

Section AlgebraModuleFacts.
Context {A : Type} `{NormedAlgebra A}.
Context {E : Type} `{NormedAlgebra E} `{A_mod : !NormedModule A E} `{!AlgebraModule A E}.
Add Ring ERingA : (ComSemiRingTheory (A := E)).

Lemma act_mul_one (a : A) x : act a x == mul (act a 1) x.
Proof. rewrite <- act_mul_r. apply act_proper; [reflexivity|ring]. Qed.

Lemma act_pow_one (a : A) n x : act_pow a n x == mul (act_pow a n 1) x.
Proof.
  induction n as [|n IH]; simpl; [ring|].
  rewrite IH, (act_mul_r a). reflexivity.
Qed.

Lemma act_pow_mul (a : A) n x y : act_pow a n (mul x y) == mul (act_pow a n x) y.
Proof. rewrite act_pow_one, (act_pow_one a n x). ring. Qed.

Lemma act_pow_mul2 (a : A) m n x y : act_pow a (m + n) (mul x y) == mul (act_pow a m x) (act_pow a n y).
Proof. rewrite act_pow_one, (act_pow_one a m x), (act_pow_one a n y), act_pow_plus, act_pow_one. ring. Qed.
End AlgebraModuleFacts.
End NormedAlgebra.
