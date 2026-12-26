(*
   Normed spaces, Banach spaces and normed algebras over the constructive reals

   Structures:
     VectorSpace E, NormedSpace E == (normed) vector spaces over the reals; the norm is
         written `|x|
     BanachSpace E == a normed space in which fast Cauchy sequences have limits
     NormedAlgebra E == a commutative semiring that is a normed space with a
         submultiplicative norm
     NormedModule A E == a normed algebra A acting on a normed space E with |a x| <= |a|
         |x|
     AlgebraModule A E == a normed algebra E that is a module over A, with a (x y) = (a
         x) y

   Definitions:
     vsub x y, vsum f n == difference and finite sums of vectors
     x + y, x - y, a *: x, a · x in vec_scope (%V) == sum and difference of vectors, and
         the products with a real a and with an element a of an algebra acting on E
     max_norm x == the maximum norm on E^d
     act_pow x k y == x^k y, for x acting on y

   Instances:
     vector_space_R, banach_space_R, normed_algebra_R == the reals with the absolute
         value
     vector_space_tuple, banach_space_tuple, normed_algebra_tuple == E^d with the
         maximum norm
     scalar_module, algebra_module, tuple_module == the reals acting on E by scalar
         multiplication, an algebra acting on itself by multiplication, and A acting on
         E^d componentwise
*)
From Stdlib Require Import QArith Arith Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveMinMax Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean.

(** * Maxima of finitely many reals *)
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

(** * Normed spaces *)

Section VectorSpace.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Class VectorSpace (E : Type) `{E_setoid : Setoid E} := {
  vzero : E;
  vadd : E -> E -> E;
  vopp : E -> E;
  vscale : R -> E -> E;
  vadd_proper :: Proper (equiv ==> equiv ==> equiv) vadd;
  vopp_proper :: Proper (equiv ==> equiv) vopp;
  vscale_proper :: Proper (equiv ==> equiv ==> equiv) vscale;
  vaddA x y z : vadd (vadd x y) z == vadd x (vadd y z);
  vaddC x y : vadd x y == vadd y x;
  vadd0 x : vadd x vzero == x;
  vaddI x : vadd x (vopp x) == vzero;
  vscale1 x : vscale 1 x == x;
  vscale_mul a b x : vscale (a * b) x == vscale a (vscale b x);
  vscale_addl a b x : vscale (a + b) x == vadd (vscale a x) (vscale b x);
  vscale_addr a x y : vscale a (vadd x y) == vadd (vscale a x) (vscale a y)
}.

Definition vsub `{VectorSpace} (x y : E) := vadd x (vopp y).
End VectorSpace.

(** Notations for vectors, as in (x - y)%V. They are used inside the bars of a norm, and
    a real factor is read in algebra_scope. *)
Declare Scope vec_scope.
Delimit Scope vec_scope with V.
Notation "x == y" := (equiv x y) : vec_scope.
Notation "0" := vzero : vec_scope.
Notation "x + y" := (vadd x y) : vec_scope.
Notation "- x" := (vopp x) : vec_scope.
Notation "x - y" := (vsub x y) : vec_scope.
Notation "a *: x" := (vscale a%alg x) (at level 40, left associativity) : vec_scope.

Section NormedSpace.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

Class NormedSpace (E : Type) `{E_vs : VectorSpace (CR := CR) E} := {
  norm : E -> R;
  norm_proper :: Proper (equiv ==> equiv) norm;
  norm_zero x : norm x == 0 -> x == 0%V;
  norm_scale a x : norm (a *: x)%V == abs a * norm x;
  norm_triangle x y : norm (x + y)%V <= norm x + norm y
}.

End NormedSpace.

Notation "`| x |" := (norm x%V) (at level 0, x at level 99, format "`| x |").

Section NormedSpaceFacts.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Section NormFacts.
Context {E : Type} `{NormedSpace (CR := CR) E}.

Lemma vscale_zero (x : E) : (0 *: x)%V == 0%V.
Proof.
  assert (Hd : vscale 0 x == vadd (vscale 0 x) (vscale 0 x))
    by (rewrite <- vscale_addl; apply vscale_proper; [ring|reflexivity]).
  transitivity (vadd (vadd (vscale 0 x) (vscale 0 x)) (vopp (vscale 0 x))).
  - rewrite vaddA, vaddI, vadd0; reflexivity.
  - rewrite <- Hd; apply vaddI.
Qed.

Lemma norm_vzero : `|0| == 0.
Proof.
  rewrite <- (vscale_zero vzero), norm_scale, (proj2 (abs_zero 0)) by reflexivity; ring.
Qed.

Lemma vopp_scale (x : E) : (- x)%V == (opp 1 *: x)%V.
Proof.
  assert (Hi : vadd x (vscale (opp 1) x) == vzero).
  { rewrite <- (vscale1 x) at 1; rewrite <- vscale_addl, <- (vscale_zero x).
    apply vscale_proper; [ring|reflexivity]. }
  rewrite <- (vadd0 (vopp x)), <- Hi, <- vaddA, (vaddC (vopp x) x), vaddI, vaddC, vadd0.
  reflexivity.
Qed.

Lemma norm_nonneg (x : E) : 0 <= `|x|.
Proof.
  assert (Ha : abs (opp 1) == 1).
  { assert (E1 : opp 1 == 0 - 1) by ring; assert (E2 : 1 - 0 == 1) by ring.
    rewrite E1, abs_minus_sym, E2, abs_pos; [reflexivity|apply le_0_1]. }
  assert (Hn : `|vopp x| == `|x|) by (rewrite vopp_scale, norm_scale, Ha; ring).
  assert (H2 : 0 <= `|x| + `|x|).
  { rewrite <- norm_vzero, <- (vaddI x); eapply le_trans; [apply norm_triangle|].
    rewrite Hn; apply le_refl. }
  intro Hlt; apply H2; eapply CRlt_trans; [apply CRplus_lt_compat_l, Hlt|].
  eapply CRle_lt_trans; [apply CRplus_0_r|exact Hlt].
Qed.

Fixpoint vsum_list {I} (f : I -> E) (l : list I) : E :=
  match l with nil => 0%V | cons i l => (f i + vsum_list f l)%V end.

Lemma vsum_list_app {I} (f : I -> E) l1 l2 :
  vsum_list f (l1 ++ l2) == (vsum_list f l1 + vsum_list f l2)%V.
Proof.
  induction l1 as [|i l1 IH]; simpl; [rewrite vaddC, vadd0; reflexivity|].
  rewrite IH, vaddA; reflexivity.
Qed.

Lemma vsum_list_flat_map {I K} (f : K -> E) (h : I -> list K) l :
  vsum_list f (flat_map h l) == vsum_list (fun i => vsum_list f (h i)) l.
Proof.
  induction l as [|i l IH]; simpl; [reflexivity|]; rewrite vsum_list_app, IH; reflexivity.
Qed.

Lemma norm_vsum_list {I} (f : I -> E) l :
  `|vsum_list f l| <= fold_right (fun i s => `|f i| + s) 0 l.
Proof.
  induction l as [|i l IH]; simpl; [rewrite norm_vzero; apply le_refl|].
  apply (le_trans _ _ _ (norm_triangle _ _)), le_le_plus_le; [apply le_refl|exact IH].
Qed.
#[global] Instance vsub_proper : Proper (equiv ==> equiv ==> equiv) (vsub (E := E)).
Proof. intros u u' Eu w w' Ew; unfold vsub; rewrite Eu, Ew; reflexivity. Qed.

Lemma vadd0_l (u : E) : (0 + u == u)%V.
Proof. rewrite vaddC; apply vadd0. Qed.

Lemma vsub_vadd_l (u w : E) : (u + w - u == w)%V.
Proof.
  unfold vsub; rewrite (vaddC u w), vaddA, vaddI; apply vadd0.
Qed.

Lemma vsub_split (u v w : E) : (u - w == u - v + (v - w))%V.
Proof.
  unfold vsub; rewrite vaddA, <- (vaddA (vopp v)), (vaddC (vopp v) v), vaddI, vadd0_l.
  reflexivity.
Qed.

Lemma vadd_vsub (u w : E) : (u == u - w + w)%V.
Proof. unfold vsub; rewrite vaddA, (vaddC (vopp w)), vaddI, vadd0; reflexivity. Qed.

Lemma norm_vsub_triangle (u v w : E) : `|u - w| <= `|u - v| + `|v - w|.
Proof. rewrite (vsub_split u v w); apply norm_triangle. Qed.

Lemma norm_vopp (u : E) : `|- u| == `|u|.
Proof.
  assert (Ha : abs (opp 1) == 1).
  { assert (E1 : opp 1 == 0 - 1) by ring; assert (E2 : 1 - 0 == 1) by ring.
    rewrite E1, abs_minus_sym, E2, abs_pos; [reflexivity|apply le_0_1]. }
  rewrite vopp_scale, norm_scale, Ha; ring.
Qed.

Lemma norm_vsub_le (u w : E) : `|u - w| <= `|u| + `|w|.
Proof. unfold vsub; rewrite <- (norm_vopp w); apply norm_triangle. Qed.

Lemma vsub_diag (u : E) : (u - u == 0)%V.
Proof. apply vaddI. Qed.

Lemma vscale_vzero a : (a *: (0 : E) == 0)%V.
Proof.
  transitivity (vscale a (vscale 0 (vzero : E))); [rewrite vscale_zero; reflexivity|].
  rewrite <- vscale_mul; transitivity (vscale 0 (vzero : E)); [apply vscale_proper; [ring|reflexivity]|apply vscale_zero].
Qed.

Lemma vopp_vadd (u w : E) : (- (u + w) == - u + - w)%V.
Proof. rewrite !vopp_scale, vscale_addr; reflexivity. Qed.

Lemma vscale_vopp a (u : E) : (a *: (- u) == - (a *: u))%V.
Proof. rewrite !vopp_scale, <- !vscale_mul; apply vscale_proper; [ring|reflexivity]. Qed.

Lemma vsub_vadd (u1 u2 w1 w2 : E) : (u1 + u2 - (w1 + w2) == u1 - w1 + (u2 - w2))%V.
Proof.
  unfold vsub; rewrite vopp_vadd, !vaddA; apply vadd_proper; [reflexivity|].
  rewrite <- !vaddA, (vaddC u2 (vopp w1)); reflexivity.
Qed.

Lemma vopp_vzero : (- (0 : E) == 0)%V.
Proof. rewrite vopp_scale; apply vscale_vzero. Qed.

Lemma vsub_vadd_r (u v w : E) : (u + v - w == u - w + v)%V.
Proof.
  rewrite <- (vadd0 w) at 1. rewrite vsub_vadd. apply vadd_proper; [reflexivity|].
  unfold vsub; rewrite vopp_vzero; apply vadd0.
Qed.

Lemma vopp_vopp (u : E) : (- (- u) == u)%V.
Proof.
  rewrite !vopp_scale, <- vscale_mul. transitivity (vscale 1 u); [apply vscale_proper; [ring|reflexivity]|apply vscale1].
Qed.

Lemma vscale_vsub a (u w : E) : (a *: (u - w) == a *: u - a *: w)%V.
Proof. unfold vsub. rewrite vscale_addr, vscale_vopp. reflexivity. Qed.

Lemma vsub_vzero (u : E) : (u - 0 == u)%V.
Proof. unfold vsub. rewrite vopp_vzero. apply vadd0. Qed.

Lemma vsub_vopp (u w : E) : (- u - - w == - (u - w))%V.
Proof. unfold vsub. rewrite vopp_vadd. reflexivity. Qed.

Lemma vopp_vsub (u w : E) : (- (u - w) == w - u)%V.
Proof. unfold vsub; rewrite vopp_vadd, vopp_vopp, vaddC; reflexivity. Qed.

Lemma norm_vsub_sym (u w : E) : `|u - w| == `|w - u|.
Proof. rewrite <- (norm_vopp (vsub w u)). apply norm_proper. symmetry. apply vopp_vsub. Qed.

Lemma vsub_eq (u w : E) : `|u - w| <= 0 -> u == w.
Proof.
  intros Z. assert (N0 : `|vsub u w| == 0) by (apply le_anti_sym; [exact Z|apply norm_nonneg]).
  rewrite (vadd_vsub u w), (norm_zero _ N0); apply vadd0_l.
Qed.

Definition vsum (f : nat -> E) N : E := vsum_list f (seq 0 N).

Lemma vsum_ext (f g : nat -> E) N : (forall n, (n < N)%nat -> f n == g n) -> vsum f N == vsum g N.
Proof.
  unfold vsum; intros Hfg; induction N as [|N IH]; [reflexivity|].
  rewrite seq_S, !vsum_list_app, IH by (intros; apply Hfg; lia); simpl.
  rewrite Hfg by lia; reflexivity.
Qed.

Lemma vsum_S (f : nat -> E) N : (vsum f (S N) == vsum f N + f N)%V.
Proof. unfold vsum; rewrite seq_S, vsum_list_app; simpl; rewrite vadd0; reflexivity. Qed.

Lemma vsum_list_map {I K} (f : K -> E) (h : I -> K) l : vsum_list f (map h l) = vsum_list (fun i => f (h i)) l.
Proof. induction l as [|i l IH]; simpl; [reflexivity|]; rewrite IH; reflexivity. Qed.

Lemma vsum_S_fun (f : nat -> E) N : vsum f (S N) == (f 0%nat + vsum (fun n => f (S n)) N)%V.
Proof. unfold vsum; simpl; rewrite <- seq_shift, vsum_list_map; reflexivity. Qed.

Lemma vsum_vsub (f g : nat -> E) N : (vsum (fun n => (f n - g n)) N == vsum f N - vsum g N)%V.
Proof.
  induction N as [|N IH]; [symmetry; apply vsub_diag|].
  rewrite !vsum_S, IH, vsub_vadd; reflexivity.
Qed.

Lemma vsum_scale a (f : nat -> E) N : (vsum (fun n => (a *: f n)) N == a *: vsum f N)%V.
Proof.
  induction N as [|N IH]; [symmetry; apply vscale_vzero|].
  rewrite !vsum_S, IH, vscale_addr; reflexivity.
Qed.

Lemma vsum_vzero N : vsum (fun _ => (0%V : E)) N == 0%V.
Proof. induction N as [|N IH]; [reflexivity|]. rewrite vsum_S, IH, vadd0. reflexivity. Qed.

Lemma vsum_vadd (a b : nat -> E) N : (vsum (fun n => (a n + b n)) N == vsum a N + vsum b N)%V.
Proof.
  induction N as [|N IH]; [simpl; rewrite vadd0; reflexivity|].
  rewrite !vsum_S, IH, !vaddA. apply vadd_proper; [reflexivity|].
  rewrite <- !vaddA. apply vadd_proper; [apply vaddC|reflexivity].
Qed.

Lemma vsum_split (a : nat -> E) M k : vsum a (M + k) == (vsum a M + vsum (fun j => a (M + j)%nat) k)%V.
Proof.
  induction k as [|k IH].
  - rewrite Nat.add_0_r. simpl. rewrite vadd0. reflexivity.
  - rewrite Nat.add_succ_r, !vsum_S, IH, vaddA. reflexivity.
Qed.

Lemma norm_vsum (f : nat -> E) N : `|vsum f N| <= sum (fun n => `|f n|) N.
Proof.
  induction N as [|N IH]; [rewrite norm_vzero; apply le_refl|].
  rewrite vsum_S, sum_S; apply (le_trans _ _ _ (norm_triangle _ _)), le_le_plus_le; [exact IH|apply le_refl].
Qed.
End NormFacts.

Class BanachSpace (E : Type) `{E_normed : NormedSpace (CR := CR) E} := {
  limit (xn : nat -> E) : (forall n, `|xn (S n) - xn n| <= npow inv2 (S n)) ->
    { x : E | forall n, `|x - xn n| <= npow inv2 n }
}.

Section TupleSpace.
Context {E : Type} `{E_vs : VectorSpace (CR := CR) E}.

Definition tuple_zero d : E^d := proj1_sig (seq_to_tuple (def := 0%V) (fun _ => 0%V) d).

Lemma tuple_zero_nth d i : (i < d)%nat -> tuple_nth i (tuple_zero d) 0%V = 0%V.
Proof. intros Hi. unfold tuple_zero. destruct seq_to_tuple as [t T]. simpl. apply T, Hi. Qed.

Ltac pointwise := apply (tuple_nth_ext' _ _ vzero vzero); intros i Hi;
  repeat first [rewrite (tuple_map2_nth _ _ _ i vzero vzero vzero Hi)
               |rewrite (tuple_map_nth _ _ i vzero vzero Hi)
               |rewrite (tuple_zero_nth _ i Hi)].

#[global] Instance vector_space_tuple d : VectorSpace (CR := CR) (E^d).
Proof.
  refine {| vzero := tuple_zero d; vadd := tuple_map2 vadd; vopp := tuple_map vopp; vscale a := tuple_map (vscale a) |}.
  - intros x x' Ex y y' Ey. pointwise.
    rewrite (tuple_nth_ext2 _ _ vzero vzero Ex i Hi), (tuple_nth_ext2 _ _ vzero vzero Ey i Hi). reflexivity.
  - intros a a' Ea x x' Ex. pointwise. rewrite Ea, (tuple_nth_ext2 _ _ vzero vzero Ex i Hi). reflexivity.
  - intros. pointwise. apply vaddA.
  - intros. pointwise. apply vaddC.
  - intros. pointwise. apply vadd0.
  - intros. pointwise. apply vaddI.
  - intros. pointwise. apply vscale1.
  - intros. pointwise. apply vscale_mul.
  - intros. pointwise. apply vscale_addl.
  - intros. pointwise. apply vscale_addr.
Defined.

Lemma vzero_nth {d} i : (i < d)%nat -> tuple_nth i (0%V : E^d) 0%V = 0%V.
Proof. apply tuple_zero_nth. Qed.

Lemma vadd_nth {d} (x y : E^d) i : (i < d)%nat -> (tuple_nth i (x + y) 0 = tuple_nth i x 0 + tuple_nth i y 0)%V.
Proof. apply tuple_map2_nth. Qed.

Lemma vopp_nth {d} (x : E^d) i : (i < d)%nat -> (tuple_nth i (- x) 0 = - tuple_nth i x 0)%V.
Proof. apply tuple_map_nth. Qed.

Lemma vscale_nth {d} a (x : E^d) i : (i < d)%nat -> (tuple_nth i (a *: x) 0 = a *: tuple_nth i x 0)%V.
Proof. apply tuple_map_nth. Qed.

Lemma vsub_nth {d} (x y : E^d) i : (i < d)%nat -> (tuple_nth i (x - y) 0 = tuple_nth i x 0 - tuple_nth i y 0)%V.
Proof. intros Hi. unfold vsub at 1. rewrite vadd_nth, vopp_nth by exact Hi. reflexivity. Qed.
End TupleSpace.

Section MaxNorm.
Context {E : Type} `{E_normed : NormedSpace (CR := CR) E}.

Definition max_norm {d} (x : E^d) : R := fold_right max 0 (map norm (proj1_sig x)).

Lemma max_norm_nonneg {d} (x : E^d) : 0 <= max_norm x.
Proof. apply fold_max_nonneg. Qed.

Lemma norm_le_max_norm {d} (x : E^d) i : (i < d)%nat -> `|tuple_nth i x 0| <= max_norm x.
Proof.
  intros Hi. apply fold_max_ub. rewrite tuple_nth_list. apply in_map, nth_In.
  destruct x as [l P]; simpl; lia.
Qed.

Lemma max_norm_lub {d} (x : E^d) c : 0 <= c -> (forall i, (i < d)%nat -> `|tuple_nth i x 0| <= c) -> max_norm x <= c.
Proof.
  intros C Hc. apply fold_max_lub; [exact C|]. intros y Y.
  apply in_map_iff in Y. destruct Y as [z [<- Z]].
  destruct (In_nth _ _ vzero Z) as [i [Hi <-]].
  rewrite <- tuple_nth_list. apply Hc. destruct x as [l P]; simpl in *; lia.
Qed.

#[global] Instance max_norm_proper d : Proper (equiv ==> equiv) (@max_norm d).
Proof.
  intros x y Exy. apply le_anti_sym; apply max_norm_lub; try apply max_norm_nonneg; intros i Hi.
  - rewrite (tuple_nth_ext2 _ _ vzero vzero Exy i Hi). apply norm_le_max_norm, Hi.
  - rewrite <- (tuple_nth_ext2 _ _ vzero vzero Exy i Hi). apply norm_le_max_norm, Hi.
Qed.

Lemma max_norm_zero {d} (x : E^d) : max_norm x == 0 -> x == 0%V.
Proof.
  intros N. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi. rewrite vzero_nth by exact Hi.
  apply norm_zero. apply le_anti_sym; [|apply norm_nonneg].
  apply (le_trans _ _ _ (norm_le_max_norm x i Hi)). rewrite N. apply le_refl.
Qed.

Lemma max_norm_scale {d} a (x : E^d) : max_norm (a *: x)%V == abs a * max_norm x.
Proof.
  apply le_anti_sym.
  - apply max_norm_lub; [apply mul_pos_pos; [apply abs_nonneg|apply max_norm_nonneg]|].
    intros i Hi. rewrite vscale_nth, norm_scale by auto.
    apply mul_le_compat_pos; [apply abs_nonneg|apply norm_le_max_norm, Hi].
  - unfold max_norm at 1. rewrite fold_max_scale by apply abs_nonneg.
    apply fold_max_lub; [apply max_norm_nonneg|]. intros y Y.
    rewrite map_map in Y. apply in_map_iff in Y. destruct Y as [z [<- Z]].
    destruct (In_nth _ _ vzero Z) as [i [Hi <-]].
    assert (Hd : (i < d)%nat) by (destruct x as [l P]; simpl in *; lia).
    rewrite <- tuple_nth_list, <- norm_scale, <- vscale_nth by exact Hd.
    apply norm_le_max_norm, Hd.
Qed.

Lemma max_norm_triangle {d} (x y : E^d) : max_norm (x + y)%V <= max_norm x + max_norm y.
Proof.
  apply max_norm_lub.
  - apply (le_trans _ (0 + 0)); [rewrite add0; apply le_refl|].
    apply le_le_plus_le; apply max_norm_nonneg.
  - intros i Hi. rewrite vadd_nth by exact Hi.
    apply (le_trans _ _ _ (norm_triangle _ _)).
    apply le_le_plus_le; apply norm_le_max_norm, Hi.
Qed.

#[global] Instance normed_space_tuple d : NormedSpace (CR := CR) (E^d) := {|
  norm := max_norm; norm_proper := max_norm_proper d; norm_zero := max_norm_zero;
  norm_scale := max_norm_scale; norm_triangle := max_norm_triangle |}.

Lemma component_fast {d} (xn : nat -> E^d) i : (i < d)%nat ->
  (forall n, `|xn (S n) - xn n| <= npow inv2 (S n)) ->
  forall n, `|tuple_nth i (xn (S n)) 0 - tuple_nth i (xn n) 0| <= npow inv2 (S n).
Proof.
  intros Hi F n. rewrite <- vsub_nth by exact Hi.
  apply (le_trans _ _ _ (norm_le_max_norm _ i Hi)). apply F.
Qed.

#[global] Instance banach_space_tuple `{!BanachSpace E} d : BanachSpace (E^d).
Proof.
  constructor. intros xn F.
  set (c i := match lt_dec i d with
              | left Hi => proj1_sig (limit _ (component_fast xn i Hi F))
              | right _ => vzero end).
  destruct (seq_to_tuple (def := vzero) c d) as [x X].
  exists x. intros n. apply (max_norm_lub (vsub x (xn n))); [apply npow_pos, inv_Sn_pos|].
  intros i Hi. rewrite vsub_nth, X by auto. unfold c.
  destruct (lt_dec i d) as [Hi'|]; [|lia].
  apply (proj2_sig (limit _ (component_fast xn i Hi' F))).
Defined.
End MaxNorm.

End NormedSpaceFacts.

Section RealNormedSpace.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing' : (ComRingTheory (A := R)).

#[global] Instance vector_space_R : VectorSpace R.
Proof.
  refine {| vzero := 0; vadd := add; vopp := opp; vscale := mul |}; intros; ring.
Defined.

#[global] Instance normed_space_R : NormedSpace R.
Proof.
  refine {| norm := abs |}.
  - intros x Hx; apply abs_zero, Hx.
  - intros; apply abs_mult.
  - intros; apply abs_triangle.
Defined.

#[global] Instance banach_space_R : BanachSpace R.
Proof. constructor; intros xn F; exact (has_limit xn F). Defined.
End RealNormedSpace.

(** * Normed algebras *)

Section NormedAlgebra.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Class NormedAlgebra (E : Type) `{E_setoid : Setoid E} `{E_rawRing : @RawRing E E_setoid}
  `{E_semiRing : @SemiRing E E_setoid E_rawRing}
  `{E_vs : @VectorSpace CR E E_setoid} `{E_normed : @NormedSpace CR E E_setoid E_vs} := {
  alg_add x y : (add x y == x + y)%V;
  alg_zero : zero == 0%V;
  alg_scale_mul a x y : (mul (a *: x) y == a *: mul x y)%V;
  norm_mul x y : `|mul x y| <= `|x| * `|y|
}.

Section AlgebraFacts.
Context {E : Type} `{NormedAlgebra E}.

Lemma ntimes_vscale n (x : E) : ntimes n x == (ntimes n 1 *: x)%V.
Proof.
  induction n as [|n IH]; simpl.
  - rewrite alg_zero. symmetry. apply vscale_zero.
  - rewrite alg_add, IH, vscale_addl, vscale1. reflexivity.
Qed.
Add Ring ERing : (ComSemiRingTheory (A := E)).

Lemma mul_vadd_r (x y z : E) : (mul x (y + z) == mul x y + mul x z)%V.
Proof. rewrite <- !alg_add. ring. Qed.

Lemma mul_vscale_r a (x y : E) : (mul x (a *: y) == a *: mul x y)%V.
Proof. rewrite mulC, alg_scale_mul, mulC. reflexivity. Qed.

Lemma mul_vzero_r (x : E) : mul x 0%V == 0%V.
Proof. rewrite <- alg_zero. ring. Qed.

Lemma mul_vsub_r (x y z : E) : (mul x (y - z) == mul x y - mul x z)%V.
Proof. unfold vsub. rewrite mul_vadd_r, !vopp_scale, mul_vscale_r. reflexivity. Qed.

Lemma mul_vsum_r (x : E) (f : nat -> E) N : mul x (vsum f N) == vsum (fun n => mul x (f n)) N.
Proof.
  induction N as [|N IH]; [apply mul_vzero_r|]. rewrite !vsum_S, mul_vadd_r, IH. reflexivity.
Qed.
End AlgebraFacts.

#[global] Instance normed_algebra_R : NormedAlgebra R.
Proof.
  constructor; intros; try reflexivity.
  - simpl. ring.
  - simpl. rewrite abs_mult. apply le_refl.
Defined.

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

(** * Normed modules *)
Class NormedModule (A E : Type) `{A_alg : NormedAlgebra A} `{E_normed : NormedSpace (CR := CR) E} := {
  act : A -> E -> E;
  act_proper :: Proper (equiv ==> equiv ==> equiv) act;
  act_vadd_l a b x : (act (a + b) x == act a x + act b x)%V;
  act_vadd_r a x y : (act a (x + y) == act a x + act a y)%V;
  act_vscale_l r a x : (act (r *: a) x == r *: act a x)%V;
  act_mul a b x : act (mul a b) x == act a (act b x);
  act_one x : act 1 x == x;
  norm_act a x : `|act a x| <= `|a| * `|x|
}.
Local Notation "a · x" := (act a x) (at level 40, left associativity) : vec_scope.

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

Section TupleModule.
Context {A E : Type} `{NormedAlgebra A} `{NormedSpace (CR := CR) E} `{!NormedModule A E}.

Lemma act_nth {d} a (x : E^d) i : (i < d)%nat -> (tuple_nth i (tuple_map (act a) x) 0 = a · tuple_nth i x 0)%V.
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

Lemma act_vscale_r a r (x : E) : (a · (r *: x) == r *: (a · x))%V.
Proof.
  transitivity (act a (act (vscale r 1) x)).
  - apply act_proper; [reflexivity|]. rewrite act_vscale_l, act_one. reflexivity.
  - rewrite <- act_mul, mul_vscale_r, <- act_vscale_l. apply act_proper; [|reflexivity].
    apply vscale_proper; [reflexivity|ring].
Qed.

Lemma act_vzero_r a : (a · (0 : E) == 0)%V.
Proof.
  transitivity (act a (vscale 0 (vzero : E))); [apply act_proper; [reflexivity|symmetry; apply vscale_zero]|].
  rewrite act_vscale_r. apply vscale_zero.
Qed.

Lemma act_vopp_l a (x : E) : (- a · x == - (a · x))%V.
Proof. rewrite !vopp_scale. apply act_vscale_l. Qed.

Lemma act_vopp_r a (x : E) : (a · (- x) == - (a · x))%V.
Proof. rewrite !vopp_scale. apply act_vscale_r. Qed.

Lemma act_vsub_l a b (x : E) : ((a - b) · x == a · x - b · x)%V.
Proof. unfold vsub. rewrite act_vadd_l, act_vopp_l. reflexivity. Qed.

Lemma act_vsub_r a (x y : E) : (a · (x - y) == a · x - a · y)%V.
Proof. unfold vsub. rewrite act_vadd_r, act_vopp_r. reflexivity. Qed.

Lemma act_comm a b (x : E) : (a · (b · x) == b · (a · x))%V.
Proof. rewrite <- !act_mul. apply act_proper; [apply mulC|reflexivity]. Qed.

Lemma act_vsum_r a (f : nat -> E) N : (a · vsum f N == vsum (fun n => (a · f n)) N)%V.
Proof.
  induction N as [|N IH]; [apply act_vzero_r|]. rewrite !vsum_S, act_vadd_r, IH. reflexivity.
Qed.

Lemma act_approx (P Q C P' Q' C' : E) h :
  (P - Q - h · C ==
  P - P' - (Q - Q') - h · (C - C') + (P' - Q' - h · C'))%V.
Proof.
  transitivity (vsub (vsub (vadd (vsub P P') P') (vadd (vsub Q Q') Q')) (act h (vadd (vsub C C') C'))).
  { rewrite <- !vadd_vsub; reflexivity. }
  rewrite act_vadd_r, !vsub_vadd; reflexivity.
Qed.

Fixpoint act_pow (x : A) (k : nat) (y : E) : E :=
  match k with O => y | S k => (x · act_pow x k y)%V end.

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

Lemma act_pow_vscale x n r y : (act_pow x n (r *: y) == r *: act_pow x n y)%V.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply act_vscale_r. Qed.

Lemma act_pow_vadd x n y z : (act_pow x n (y + z) == act_pow x n y + act_pow x n z)%V.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply act_vadd_r. Qed.

Lemma act_pow_vzero x n : act_pow x n 0%V == 0%V.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply act_vzero_r. Qed.

Lemma act_pow_vsum x n (f : nat -> E) N : act_pow x n (vsum f N) == vsum (fun j => act_pow x n (f j)) N.
Proof.
  induction N as [|N IH]; [apply act_pow_vzero|]. rewrite !vsum_S, act_pow_vadd, IH. reflexivity.
Qed.
End ModuleFacts.

Lemma act_pow_real {E : Type} `{NormedSpace (CR := CR) E} (t : R) n (y : E) :
  (act_pow (NormedModule0 := scalar_module) t n y == npow t n *: y)%V.
Proof.
  induction n as [|n IH]; simpl; [symmetry; apply vscale1|].
  change (vscale t (act_pow (NormedModule0 := scalar_module) t n y) == vscale (t * npow t n) y).
  rewrite IH, vscale_mul; reflexivity.
Qed.

Class AlgebraModule (A E : Type) `{A_alg : NormedAlgebra A} `{E_alg : NormedAlgebra E}
  `{A_mod : !NormedModule A E} := {
  act_mul_r (a : A) (x y : E) : (a · mul x y == mul (a · x) y)%V
}.

#[global] Instance scalar_algebra_module {E : Type} `{NormedAlgebra E} : AlgebraModule R E (A_mod := scalar_module).
Proof. constructor. intros k x y. simpl. symmetry. apply alg_scale_mul. Qed.

#[global] Instance algebra_algebra_module {E : Type} `{NormedAlgebra E} : AlgebraModule E E (A_mod := algebra_module).
Proof. constructor. intros k x y. simpl. symmetry. apply mulA. Qed.

Section AlgebraModuleFacts.
Context {A : Type} `{NormedAlgebra A}.
Context {E : Type} `{NormedAlgebra E} `{A_mod : !NormedModule A E} `{!AlgebraModule A E}.
Add Ring ERingA : (ComSemiRingTheory (A := E)).

Lemma act_mul_one (a : A) x : (a · x)%V == mul (a · 1)%V x.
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

Notation "a · x" := (act a x) (at level 40, left associativity) : vec_scope.
