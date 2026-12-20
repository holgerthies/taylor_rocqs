(* Normed vector spaces and Banach spaces over the reals, and R^d with the maximum norm
   (maxnorm.v) as an instance. *)
From Stdlib Require Import QArith Arith Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals Reals.Abstract.ConstructiveMinMax.
Require Import algebra archimedean tuple maxnorm.

Section NormedSpace.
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

Class NormedSpace (E : Type) `{E_vs : VectorSpace E} := {
  norm : E -> R;
  norm_proper :: Proper (equiv ==> equiv) norm;
  norm_zero x : norm x == 0 -> x == vzero;
  norm_scale a x : norm (vscale a x) == abs a * norm x;
  norm_triangle x y : norm (vadd x y) <= norm x + norm y
}.

(* a sequence whose neighbours are 2^-(n+1) close has a limit, given as data *)
Local Notation "`| x |" := (norm x) (at level 0, x at level 99).

Section NormFacts.
Context {E : Type} `{NormedSpace E}.

(* the class has no nonnegativity axiom for the norm; it follows from the others *)
Lemma vscale_zero (x : E) : vscale 0 x == vzero.
Proof.
  assert (Hd : vscale 0 x == vadd (vscale 0 x) (vscale 0 x))
    by (rewrite <- vscale_addl; apply vscale_proper; [ring|reflexivity]).
  transitivity (vadd (vadd (vscale 0 x) (vscale 0 x)) (vopp (vscale 0 x))).
  - rewrite vaddA, vaddI, vadd0; reflexivity.
  - rewrite <- Hd; apply vaddI.
Qed.

Lemma norm_vzero : `|vzero| == 0.
Proof.
  rewrite <- (vscale_zero vzero), norm_scale, (proj2 (abs_zero 0)) by reflexivity; ring.
Qed.

Lemma vopp_scale (x : E) : vopp x == vscale (opp 1) x.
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
  (* 0 <= |x| + |x| excludes |x| < 0 *)
  intro Hlt; apply H2; eapply CRlt_trans; [apply CRplus_lt_compat_l, Hlt|].
  eapply CRle_lt_trans; [apply CRplus_0_r|exact Hlt].
Qed.

(* finite sums in E *)
Fixpoint vsum_list {I} (f : I -> E) (l : list I) : E :=
  match l with nil => vzero | cons i l => vadd (f i) (vsum_list f l) end.

Lemma vsum_list_app {I} (f : I -> E) l1 l2 :
  vsum_list f (l1 ++ l2) == vadd (vsum_list f l1) (vsum_list f l2).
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
(* vector identities *)
#[global] Instance vsub_proper : Proper (equiv ==> equiv ==> equiv) (vsub (E := E)).
Proof. intros u u' Eu w w' Ew; unfold vsub; rewrite Eu, Ew; reflexivity. Qed.

Lemma vadd0_l (u : E) : vadd vzero u == u.
Proof. rewrite vaddC; apply vadd0. Qed.

Lemma vsub_vadd_l (u w : E) : vsub (vadd u w) u == w.
Proof.
  unfold vsub; rewrite (vaddC u w), vaddA, vaddI; apply vadd0.
Qed.

Lemma vsub_split (u v w : E) : vsub u w == vadd (vsub u v) (vsub v w).
Proof.
  unfold vsub; rewrite vaddA, <- (vaddA (vopp v)), (vaddC (vopp v) v), vaddI, vadd0_l.
  reflexivity.
Qed.

Lemma vadd_vsub (u w : E) : u == vadd (vsub u w) w.
Proof. unfold vsub; rewrite vaddA, (vaddC (vopp w)), vaddI, vadd0; reflexivity. Qed.

Lemma norm_vsub_triangle (u v w : E) : `|vsub u w| <= `|vsub u v| + `|vsub v w|.
Proof. rewrite (vsub_split u v w); apply norm_triangle. Qed.

Lemma norm_vopp (u : E) : `|vopp u| == `|u|.
Proof.
  assert (Ha : abs (opp 1) == 1).
  { assert (E1 : opp 1 == 0 - 1) by ring; assert (E2 : 1 - 0 == 1) by ring.
    rewrite E1, abs_minus_sym, E2, abs_pos; [reflexivity|apply le_0_1]. }
  rewrite vopp_scale, norm_scale, Ha; ring.
Qed.

Lemma norm_vsub_le (u w : E) : `|vsub u w| <= `|u| + `|w|.
Proof. unfold vsub; rewrite <- (norm_vopp w); apply norm_triangle. Qed.

Lemma vsub_diag (u : E) : vsub u u == vzero.
Proof. apply vaddI. Qed.

Lemma vscale_vzero a : vscale a (vzero : E) == vzero.
Proof.
  transitivity (vscale a (vscale 0 (vzero : E))); [rewrite vscale_zero; reflexivity|].
  rewrite <- vscale_mul; transitivity (vscale 0 (vzero : E)); [apply vscale_proper; [ring|reflexivity]|apply vscale_zero].
Qed.

Lemma vopp_vadd (u w : E) : vopp (vadd u w) == vadd (vopp u) (vopp w).
Proof. rewrite !vopp_scale, vscale_addr; reflexivity. Qed.

Lemma vscale_vopp a (u : E) : vscale a (vopp u) == vopp (vscale a u).
Proof. rewrite !vopp_scale, <- !vscale_mul; apply vscale_proper; [ring|reflexivity]. Qed.

Lemma vscale_sub_l a b (u : E) : vscale (a - b) u == vsub (vscale a u) (vscale b u).
Proof.
  unfold vsub; rewrite vopp_scale, <- vscale_mul, <- vscale_addl; apply vscale_proper; [ring|reflexivity].
Qed.

(* (u1 + u2) - (w1 + w2) = (u1 - w1) + (u2 - w2) *)
Lemma vsub_vadd (u1 u2 w1 w2 : E) : vsub (vadd u1 u2) (vadd w1 w2) == vadd (vsub u1 w1) (vsub u2 w2).
Proof.
  unfold vsub; rewrite vopp_vadd, !vaddA; apply vadd_proper; [reflexivity|].
  rewrite <- !vaddA, (vaddC u2 (vopp w1)); reflexivity.
Qed.

Lemma vopp_vzero : vopp (vzero : E) == vzero.
Proof. rewrite vopp_scale; apply vscale_vzero. Qed.

Lemma vsub_vadd_r (u v w : E) : vsub (vadd u v) w == vadd (vsub u w) v.
Proof.
  rewrite <- (vadd0 w) at 1. rewrite vsub_vadd. apply vadd_proper; [reflexivity|].
  unfold vsub; rewrite vopp_vzero; apply vadd0.
Qed.

Lemma vopp_vopp (u : E) : vopp (vopp u) == u.
Proof.
  rewrite !vopp_scale, <- vscale_mul. transitivity (vscale 1 u); [apply vscale_proper; [ring|reflexivity]|apply vscale1].
Qed.

Lemma norm_vsub_sym (u w : E) : `|vsub u w| == `|vsub w u|.
Proof.
  rewrite <- (norm_vopp (vsub w u)). apply norm_proper.
  unfold vsub; rewrite vopp_vadd, vopp_vopp, vaddC; reflexivity.
Qed.

(* splitting off approximations A', B', C' of A, B, C in A - B - h C *)
Lemma vsub_approx (A B C A' B' C' : E) h :
  vsub (vsub A B) (vscale h C) ==
  vadd (vsub (vsub (vsub A A') (vsub B B')) (vscale h (vsub C C'))) (vsub (vsub A' B') (vscale h C')).
Proof.
  transitivity (vsub (vsub (vadd (vsub A A') A') (vadd (vsub B B') B')) (vscale h (vadd (vsub C C') C'))).
  { rewrite <- !vadd_vsub; reflexivity. }
  rewrite vscale_addr, !vsub_vadd; reflexivity.
Qed.

(* two vectors whose distance is at most every eps > 0 are equal *)
Lemma vsub_eq (u w : E) : `|vsub u w| <= 0 -> u == w.
Proof.
  intros Z. assert (N0 : `|vsub u w| == 0) by (apply le_anti_sym; [exact Z|apply norm_nonneg]).
  rewrite (vadd_vsub u w), (norm_zero _ N0); apply vadd0_l.
Qed.

(* finite sums over 0, ..., N - 1 *)
Definition vsum (f : nat -> E) N : E := vsum_list f (seq 0 N).

Lemma vsum_ext (f g : nat -> E) N : (forall n, (n < N)%nat -> f n == g n) -> vsum f N == vsum g N.
Proof.
  unfold vsum; intros Hfg; induction N as [|N IH]; [reflexivity|].
  rewrite seq_S, !vsum_list_app, IH by (intros; apply Hfg; lia); simpl.
  rewrite Hfg by lia; reflexivity.
Qed.

Lemma vsum_S (f : nat -> E) N : vsum f (S N) == vadd (vsum f N) (f N).
Proof. unfold vsum; rewrite seq_S, vsum_list_app; simpl; rewrite vadd0; reflexivity. Qed.

Lemma vsum_list_map {I K} (f : K -> E) (h : I -> K) l : vsum_list f (map h l) = vsum_list (fun i => f (h i)) l.
Proof. induction l as [|i l IH]; simpl; [reflexivity|]; rewrite IH; reflexivity. Qed.

Lemma vsum_S_fun (f : nat -> E) N : vsum f (S N) == vadd (f 0%nat) (vsum (fun n => f (S n)) N).
Proof. unfold vsum; simpl; rewrite <- seq_shift, vsum_list_map; reflexivity. Qed.

Lemma vsum_vsub (f g : nat -> E) N : vsum (fun n => vsub (f n) (g n)) N == vsub (vsum f N) (vsum g N).
Proof.
  induction N as [|N IH]; [symmetry; apply vsub_diag|].
  rewrite !vsum_S, IH, vsub_vadd; reflexivity.
Qed.

Lemma vsum_scale a (f : nat -> E) N : vsum (fun n => vscale a (f n)) N == vscale a (vsum f N).
Proof.
  induction N as [|N IH]; [symmetry; apply vscale_vzero|].
  rewrite !vsum_S, IH, vscale_addr; reflexivity.
Qed.

Lemma vsum_vzero N : vsum (fun _ => (vzero : E)) N == vzero.
Proof. induction N as [|N IH]; [reflexivity|]. rewrite vsum_S, IH, vadd0. reflexivity. Qed.

Lemma vsum_vadd (a b : nat -> E) N : vsum (fun n => vadd (a n) (b n)) N == vadd (vsum a N) (vsum b N).
Proof.
  induction N as [|N IH]; [simpl; rewrite vadd0; reflexivity|].
  rewrite !vsum_S, IH, !vaddA. apply vadd_proper; [reflexivity|].
  rewrite <- !vaddA. apply vadd_proper; [apply vaddC|reflexivity].
Qed.

Lemma vsum_split (a : nat -> E) M k : vsum a (M + k) == vadd (vsum a M) (vsum (fun j => a (M + j)%nat) k).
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

Class BanachSpace (E : Type) `{E_normed : NormedSpace E} := {
  limit (xn : nat -> E) : (forall n, `|vsub (xn (S n)) (xn n)| <= npow inv2 (S n)) ->
    { x : E | forall n, `|vsub x (xn n)| <= npow inv2 n }
}.

(* R^d with componentwise operations and the maximum norm *)
#[global] Instance vector_space_tuple d : VectorSpace (R^d).
Proof.
  refine {| vzero := 0; vadd := add; vopp := opp; vscale := scalar_mult;
    vaddA := addA; vaddC := addC; vadd0 := add0; vaddI := addI |}.
  all: intros; apply (tuple_nth_ext' _ _ 0 0); intros i Hi;
    rewrite ?vec_plus_spec, ?scalar_mult_spec, ?vec_plus_spec, ?scalar_mult_spec by auto; ring.
Defined.

#[global] Instance normed_space_tuple d : NormedSpace (R^d) := {|
  norm := max_norm; norm_zero := max_norm_zero;
  norm_scale := max_norm_scale; norm_triangle := max_norm_triangle |}.

Lemma vsub_nth {d} (x y : R^d) i : (i < d)%nat -> (vsub x y) \_ i == x \_ i - y \_ i.
Proof. apply vec_minus_nth. Qed.

Lemma component_fast {d} (xn : nat -> R^d) i : (i < d)%nat ->
  (forall n, `|vsub (xn (S n)) (xn n)| <= npow inv2 (S n)) ->
  fast_cauchy_neighboring (fun n => (xn n) \_ i).
Proof.
  intros Hi F n. rewrite <- vsub_nth by auto.
  apply (le_trans _ _ _ (abs_le_max_norm _ i Hi)). apply F.
Qed.

(* the limit is taken componentwise *)
#[global] Instance banach_space_tuple d : BanachSpace (R^d).
Proof.
  constructor. intros xn F.
  set (c i := match lt_dec i d with
              | left Hi => proj1_sig (has_limit _ (component_fast xn i Hi F))
              | right _ => 0 end).
  destruct (seq_to_tuple (def := 0) c d) as [x X].
  exists x. intros n. apply (max_norm_lub (vsub x (xn n))); [apply npow_pos, inv_Sn_pos|].
  intros i Hi. rewrite vsub_nth, X by auto. unfold c.
  destruct (lt_dec i d) as [Hi'|]; [|lia].
  apply (proj2_sig (has_limit _ (component_fast xn i Hi' F))).
Defined.

End NormedSpace.

Notation "`| x |" := (norm x) (at level 0, x at level 99, format "`| x |").

(* the reals themselves, with norm abs; limits from has_limit (archimedean.v) *)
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

(* a bounded action of a normed space K on a normed space E: |k e| <= |k| |e|.
   Instances: R by scalar multiplication (here), a normed algebra on itself (normedalgebra.v). *)
Section Actions.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

Class BoundedAction (K E : Type) `{K_normed : NormedSpace (CR := CR) K} `{E_normed : NormedSpace (CR := CR) E} := {
  act : K -> E -> E;
  act_proper :: Proper (equiv ==> equiv ==> equiv) act;
  norm_act k e : `|act k e| <= `|k| * `|e|
}.

#[global] Instance scalar_action {E : Type} `{NormedSpace (CR := CR) E} : BoundedAction R E.
Proof.
  refine {| act := vscale |}. intros k e. rewrite norm_scale. apply le_refl.
Defined.

Section ActionPowers.
Context {K E : Type} `{K_normed : NormedSpace (CR := CR) K} `{E_normed : NormedSpace (CR := CR) E}.
Context `{!BoundedAction K E}.
(* x^k y = x (x ... (x y)) *)
Fixpoint act_pow (x : K) (k : nat) (y : E) : E :=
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
End ActionPowers.

(* real scalars act by scalar multiplication *)
Lemma act_pow_real {E : Type} `{NormedSpace (CR := CR) E} (t : R) n (y : E) :
  act_pow (BoundedAction0 := scalar_action) t n y == vscale (npow t n) y.
Proof.
  induction n as [|n IH]; simpl; [symmetry; apply vscale1|].
  change (vscale t (act_pow (BoundedAction0 := scalar_action) t n y) == vscale (t * npow t n) y).
  rewrite IH, vscale_mul; reflexivity.
Qed.
End Actions.
