(* Maxima of finitely many reals, normed and Banach spaces, normed algebras and modules. *)
From Stdlib Require Import QArith Arith Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveMinMax Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean.

(* Maxima of finitely many reals, for the maximum norm on E^d. *)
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

(* Normed vector spaces and Banach spaces over the reals; E^d with componentwise
   operations, the maximum norm and componentwise limits as an instance, and R. *)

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

Lemma vscale_vsub a (u w : E) : vscale a (vsub u w) == vsub (vscale a u) (vscale a w).
Proof. unfold vsub. rewrite vscale_addr, vscale_vopp. reflexivity. Qed.

Lemma vsub_vzero (u : E) : vsub u vzero == u.
Proof. unfold vsub. rewrite vopp_vzero. apply vadd0. Qed.

Lemma vsub_vopp (u w : E) : vsub (vopp u) (vopp w) == vopp (vsub u w).
Proof. unfold vsub. rewrite vopp_vadd. reflexivity. Qed.

Lemma vopp_vsub (u w : E) : vopp (vsub u w) == vsub w u.
Proof. unfold vsub; rewrite vopp_vadd, vopp_vopp, vaddC; reflexivity. Qed.

Lemma norm_vsub_sym (u w : E) : `|vsub u w| == `|vsub w u|.
Proof. rewrite <- (norm_vopp (vsub w u)). apply norm_proper. symmetry. apply vopp_vsub. Qed.

(* splitting off approximations A', B', C' of A, B, C in A - B - h C *)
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

(* E^d with componentwise operations *)
Section TupleSpace.
Context {E : Type} `{E_vs : VectorSpace E}.

Definition tuple_zero d : E^d := proj1_sig (seq_to_tuple (def := vzero) (fun _ => vzero) d).

Lemma tuple_zero_nth d i : (i < d)%nat -> tuple_nth i (tuple_zero d) vzero = vzero.
Proof. intros Hi. unfold tuple_zero. destruct seq_to_tuple as [t T]. simpl. apply T, Hi. Qed.

Ltac pointwise := apply (tuple_nth_ext' _ _ vzero vzero); intros i Hi;
  repeat first [rewrite (tuple_map2_nth _ _ _ i vzero vzero vzero Hi)
               |rewrite (tuple_map_nth _ _ i vzero vzero Hi)
               |rewrite (tuple_zero_nth _ i Hi)].

#[global] Instance vector_space_tuple d : VectorSpace (E^d).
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

Lemma vzero_nth {d} i : (i < d)%nat -> tuple_nth i (vzero : E^d) vzero = vzero.
Proof. apply tuple_zero_nth. Qed.

Lemma vadd_nth {d} (x y : E^d) i : (i < d)%nat -> tuple_nth i (vadd x y) vzero = vadd (tuple_nth i x vzero) (tuple_nth i y vzero).
Proof. apply tuple_map2_nth. Qed.

Lemma vopp_nth {d} (x : E^d) i : (i < d)%nat -> tuple_nth i (vopp x) vzero = vopp (tuple_nth i x vzero).
Proof. apply tuple_map_nth. Qed.

Lemma vscale_nth {d} a (x : E^d) i : (i < d)%nat -> tuple_nth i (vscale a x) vzero = vscale a (tuple_nth i x vzero).
Proof. apply tuple_map_nth. Qed.

Lemma vsub_nth {d} (x y : E^d) i : (i < d)%nat -> tuple_nth i (vsub x y) vzero = vsub (tuple_nth i x vzero) (tuple_nth i y vzero).
Proof. intros Hi. unfold vsub at 1. rewrite vadd_nth, vopp_nth by exact Hi. reflexivity. Qed.
End TupleSpace.

(* the maximum norm max_i |x_i| on E^d *)
Section MaxNorm.
Context {E : Type} `{E_normed : NormedSpace E}.

Definition max_norm {d} (x : E^d) : R := fold_right max 0 (map norm (proj1_sig x)).

Lemma max_norm_nonneg {d} (x : E^d) : 0 <= max_norm x.
Proof. apply fold_max_nonneg. Qed.

Lemma norm_le_max_norm {d} (x : E^d) i : (i < d)%nat -> `|tuple_nth i x vzero| <= max_norm x.
Proof.
  intros Hi. apply fold_max_ub. rewrite tuple_nth_list. apply in_map, nth_In.
  destruct x as [l P]; simpl; lia.
Qed.

Lemma max_norm_lub {d} (x : E^d) c : 0 <= c -> (forall i, (i < d)%nat -> `|tuple_nth i x vzero| <= c) -> max_norm x <= c.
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

Lemma max_norm_zero {d} (x : E^d) : max_norm x == 0 -> x == vzero.
Proof.
  intros N. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi. rewrite vzero_nth by exact Hi.
  apply norm_zero. apply le_anti_sym; [|apply norm_nonneg].
  apply (le_trans _ _ _ (norm_le_max_norm x i Hi)). rewrite N. apply le_refl.
Qed.

Lemma max_norm_scale {d} a (x : E^d) : max_norm (vscale a x) == abs a * max_norm x.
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

Lemma max_norm_triangle {d} (x y : E^d) : max_norm (vadd x y) <= max_norm x + max_norm y.
Proof.
  apply max_norm_lub.
  - apply (le_trans _ (0 + 0)); [rewrite add0; apply le_refl|].
    apply le_le_plus_le; apply max_norm_nonneg.
  - intros i Hi. rewrite vadd_nth by exact Hi.
    apply (le_trans _ _ _ (norm_triangle _ _)).
    apply le_le_plus_le; apply norm_le_max_norm, Hi.
Qed.

#[global] Instance normed_space_tuple d : NormedSpace (E^d) := {|
  norm := max_norm; norm_proper := max_norm_proper d; norm_zero := max_norm_zero;
  norm_scale := max_norm_scale; norm_triangle := max_norm_triangle |}.

Lemma component_fast {d} (xn : nat -> E^d) i : (i < d)%nat ->
  (forall n, `|vsub (xn (S n)) (xn n)| <= npow inv2 (S n)) ->
  forall n, `|vsub (tuple_nth i (xn (S n)) vzero) (tuple_nth i (xn n) vzero)| <= npow inv2 (S n).
Proof.
  intros Hi F n. rewrite <- vsub_nth by exact Hi.
  apply (le_trans _ _ _ (norm_le_max_norm _ i Hi)). apply F.
Qed.

(* the limit is taken componentwise *)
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

(* Commutative normed algebras: a commutative semiring and a normed space over the reals
   with the same addition and zero, a bilinear multiplication and a submultiplicative norm.
   Instances: R, and E^d for a normed algebra E with the componentwise product and the
   maximum norm. *)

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
