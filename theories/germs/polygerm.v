(* Polynomials as germs: a germ whose coefficients are the derivatives at 0 of a polynomial q
   in S d variables over a complete normed algebra E has the value q(x) at every point
   x : E^(S d) of its domain (poly_germ_eval).  Points act by multiplication (the algebra
   action of E on itself). *)
From Stdlib Require Import QArith Qpower Qround ZArith List Arith Lia Permutation.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers combinatorics tuple polynomial polyivp.
Require Import multiindex indexset normedspace normedalgebra germ germeval formalsolution polyhurwitz listsum.
Import ListNotations.

(* evaluation uses E acting on itself by multiplication *)
#[local] Remove Hints normedspace.scalar_action : typeclass_instances.

(* evaluation of a polynomial over a semiring as a sum over a box of multi-indices *)
Section Box.
Context `{A_semiRing : SemiRing}.
Add Ring BRing : (ComSemiRingTheory (A := A)).
Local Open Scope algebra_scope.

(* a bound on all list lengths in q: q has no coefficients outside the box [0, B)^e *)
Fixpoint pbound (e : nat) : @mpoly A e -> nat :=
  match e return @mpoly A e -> nat with
  | O => fun _ => O
  | S e' => fun p => Nat.max (length p) (fold_right Nat.max O (map (pbound e') p))
  end.

Lemma pbound_nth e (p : @mpoly A (S e)) i : Nat.le (pbound e (nth i p (0 : @mpoly A e))) (pbound (S e) p).
Proof.
  destruct (Nat.lt_ge_cases i (length p)) as [Hi|Hi].
  - assert (Hm : forall y l, In y l -> (y <= fold_right Nat.max O l)%nat).
    { intros y l; induction l as [|z l IH]; simpl; [tauto|]; intros [->|Hy]; [lia|specialize (IH Hy); lia]. }
    simpl. pose proof (Hm _ _ (in_map (pbound e) _ _ (nth_In p (0 : @mpoly A e) Hi))). lia.
  - rewrite nth_overflow by exact Hi. destruct e; simpl; lia.
Qed.

(* the multi-indices in the box [0, B)^e *)
Fixpoint mi_box (e B : nat) : list (multi_index e) :=
  match e return list (multi_index e) with
  | O => [tt]
  | S e' => list_prod (seq 0 B) (mi_box e' B)
  end.

Fixpoint mi_inbox (e B : nat) : multi_index e -> bool :=
  match e return multi_index e -> bool with
  | O => fun _ => true
  | S e' => fun a => (fst a <? B) && mi_inbox e' B (snd a)
  end.

Lemma mi_box_spec e B a : In a (mi_box e B) <-> mi_inbox e B a = true.
Proof.
  induction e as [|e IH]; [destruct a; simpl; tauto|].
  destruct a as [n b]; simpl. rewrite in_prod_iff, in_seq, IH, andb_true_iff, Nat.ltb_lt.
  split; [intros [[_ H1] H2]; split; [lia|exact H2]|intros [H1 H2]; split; [lia|exact H2]].
Qed.

Lemma mi_box_nodup e B : NoDup (mi_box e B).
Proof.
  induction e as [|e IH]; [repeat constructor; simpl; tauto|].
  apply NoDup_list_prod; [apply seq_NoDup|exact IH].
Qed.

Lemma mi_inbox_degree e B a : mi_inbox e B a = true -> (mi_degree e a <= e * B)%nat.
Proof.
  induction e as [|e IH]; [simpl; lia|].
  destruct a as [n b]; simpl; rewrite andb_true_iff, Nat.ltb_lt; intros [Hn Hb].
  specialize (IH b Hb); lia.
Qed.

(* coefficients outside the box vanish *)
Lemma coeff_outside e (q : @mpoly A e) B a : (pbound e q <= B)%nat -> mi_inbox e B a = false ->
  poly_coeff q (to_tuple e a) == 0.
Proof.
  revert q; induction e as [|e IH]; intros q Hq Ha; [discriminate|].
  destruct a as [n b]; change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
  rewrite poly_coeff_cons; simpl in Ha.
  destruct (n <? B) eqn:Hn; simpl in Ha.
  - apply IH; [eapply Nat.le_trans; [apply pbound_nth|exact Hq]|exact Ha].
  - apply Nat.ltb_ge in Hn. rewrite nth_overflow by (simpl in Hq; lia). apply poly_coeff0.
Qed.

(* the monomial x^a for the coordinates x_i = f i *)
Fixpoint mono (e : nat) (f : nat -> A) : multi_index e -> A :=
  match e return multi_index e -> A with
  | O => fun _ => 1
  | S e' => fun a => npow (f O) (fst a) * mono e' (fun i => f (S i)) (snd a)
  end.

Lemma mono_ext_lt e f g a : (forall i, (i < e)%nat -> f i == g i) -> mono e f a == mono e g a.
Proof.
  revert f g; induction e as [|e IH]; intros f g Hfg; [reflexivity|].
  destruct a as [n b]; simpl. apply ring_eq_mult_eq; [|apply IH; intros i Hi; apply Hfg; lia].
  induction n as [|n IHn]; simpl; [reflexivity|]. apply ring_eq_mult_eq; [apply Hfg; lia|exact IHn].
Qed.

Lemma eval_cons_sum e (p : @mpoly A (S e)) hd (tl : A^e) B : (length p <= B)%nat ->
  p.[tuple_cons hd tl] == lsum (fun i => (nth i p (0 : @mpoly A e)).[tl] * npow hd i) (seq 0 B).
Proof.
  revert B; induction p as [|p0 p IH]; intros B HB.
  - change ((([] : @mpoly A (S e)) : @mpoly A (S e)).[tuple_cons hd tl]) with ((0 : @mpoly A (S e)).[tuple_cons hd tl]).
    rewrite zero_poly_eval.
    symmetry; apply lsum_zero; intros i _. destruct i; simpl; rewrite zero_poly_eval; ring.
  - destruct B as [|B]; [simpl in HB; lia|].
    rewrite eval_tuple_cons. simpl seq; simpl lsum. rewrite <- seq_shift, lsum_map.
    rewrite (IH B) by (simpl in HB; lia). rewrite lsum_mul_l.
    simpl nth; simpl npow. apply ring_eq_plus_eq; [ring|].
    apply lsum_ext; intros i _; ring.
Qed.

(* evaluation as a sum over the box *)
Lemma eval_box e (q : @mpoly A e) (x : A^e) B : (pbound e q <= B)%nat ->
  q.[x] == lsum (fun a => poly_coeff q (to_tuple e a) * mono e (fun i => tuple_nth i x 0) a) (mi_box e B).
Proof.
  revert q x; induction e as [|e IH]; intros q x Hq.
  { cbn [mi_box lsum fold_right mono]. rewrite mul1, add0. reflexivity. }
  destruct (destruct_tuple_cons x) as [hd [tl ->]].
  rewrite (eval_cons_sum e q hd tl B) by (simpl in Hq; lia).
  symmetry; etransitivity; [apply (lsum_list_prod_nested (X := nat) (Y := multi_index e))|]; symmetry.
  apply lsum_ext; intros i _.
  rewrite (IH (nth i q (0 : @mpoly A e)) tl) by (eapply Nat.le_trans; [apply pbound_nth|exact Hq]).
  rewrite mulC, lsum_mul_l. apply lsum_ext; intros b _.
  change (to_tuple (S e) (i, b)) with (tuple_cons i (to_tuple e b)); rewrite poly_coeff_cons.
  cbn [mono fst snd]; rewrite tuple_nth_cons_hd.
  rewrite (mono_ext_lt e (fun j => tuple_nth (S j) (tuple_cons hd tl) 0) (fun j => tuple_nth j tl 0) b)
    by (intros j _; rewrite tuple_nth_cons_tl; reflexivity).
  rewrite <- !mulA, (mulC (npow hd i)); reflexivity.
Qed.

End Box.

Section PolyGerm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring PGRing : (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring PGERing : (ComSemiRingTheory (A := E)).
Local Open Scope algebra_scope.

Variable d : nat.
Local Notation T := (derivatives (eval_at (0 : E^(S d))) (S d)).

(* the terms of the germ are q_a x^a *)
Lemma act_mono_mul e f a (y : E) : act_mono e f a y == mono e f a * y.
Proof.
  assert (P : forall k n (z : E), act_pow k n z == npow k n * z).
  { intros k n z. induction n as [|n IHn]; simpl; [ring|]. change (act k (act_pow k n z)) with (k * act_pow k n z).
    rewrite IHn; ring. }
  revert f y; induction e as [|e IH]; intros f y; simpl; [ring|].
  rewrite P, IH; ring.
Qed.

Lemma poly_term (c : multi_index (S d) -> E) (q : @mpoly E (S d)) (x : E^(S d)) a : c a == T q a ->
  germ_term (J := multi_index (S d)) c x a
  == poly_coeff q (to_tuple (S d) a) * mono (S d) (fun i => tuple_nth i x 0) a.
Proof.
  intros Hc. unfold germ_term; cbn [to_mi idx_dim multi_index_IndexSet].
  rewrite act_mono_mul, Hc, derivatives_coeff.
  rewrite (mono_ext_lt (S d) _ (fun i => tuple_nth i x 0) a) by (intros i Hi; apply (tuple_nth_ext2 x x); [reflexivity|exact Hi]).
  assert (F : inv_idx_fact (J := multi_index (S d)) a * ntimes (idx_fact a) 1 == (1 : R)).
  { rewrite <- ntimes_embed. unfold inv_idx_fact; rewrite embNatQ, <- archimedean.Qmult, <- Q1; apply injectQ_proper.
    rewrite Qmult_comm; apply Qmult_inv_r. pose proof (idx_fact_pos a) as P.
    intros Ez; unfold QArith_base.Qeq in Ez; cbn [Qnum Qden inject_Z] in Ez; lia. }
  rewrite <- ntimes_mult, ntimes_vscale, <- vscale_mul, F, vscale1. apply mulC.
Qed.

(* finite sums of vectors are sums in the semiring *)
Lemma vsum_list_lsum {I} (f : I -> E) l : vsum_list f l == lsum f l.
Proof. induction l as [|i l IH]; simpl; [symmetry; apply alg_zero|rewrite IH, alg_add; reflexivity]. Qed.

Lemma in_degrees_lt (a : multi_index (S d)) N :
  In a (flat_map of_degree (seq 0 N)) <-> (mi_degree (S d) a < N)%nat.
Proof.
  rewrite in_flat_map; split.
  - intros [n [Hn Ha]]; apply in_seq in Hn; apply of_degree_spec in Ha.
    change (degree a) with (mi_degree (S d) a) in Ha; lia.
  - intros Hl; exists (mi_degree (S d) a); split; [apply in_seq; lia|apply of_degree_spec; reflexivity].
Qed.

(* the partial sums of degree < N are q(x) once N exceeds the degree of q *)
Lemma poly_germ_partial (g : germ (J := multi_index (S d)) (E := E)) q :
  (forall a, germ_coeffs g a == T q a) -> forall (x : E^(S d)) N, (S d * pbound (S d) q < N)%nat ->
  germ_partial g x N == q.[x].
Proof.
  intros Hg x N HN; set (B := pbound (S d) q).
  set (h a := poly_coeff q (to_tuple (S d) a) * mono (S d) (fun i => tuple_nth i x 0) a).
  transitivity (lsum h (flat_map of_degree (seq 0 N))).
  { unfold germ_partial, germ_block. rewrite vsum_list_lsum, lsum_flat_map.
    apply lsum_ext; intros n _. rewrite vsum_list_lsum. apply lsum_ext; intros a _. apply poly_term, Hg. }
  rewrite (eval_box (S d) q x B) by reflexivity.
  rewrite (lsum_filter h (mi_inbox (S d) B)).
  rewrite (lsum_zero h (filter (fun a => negb (mi_inbox (S d) B a)) _)), add0.
  - apply lsum_perm, NoDup_Permutation; [apply NoDup_filter, of_degrees_nodup|apply mi_box_nodup|].
    intros a; rewrite filter_In, in_degrees_lt, mi_box_spec; split; [tauto|].
    intros Ha; split; [pose proof (mi_inbox_degree _ _ _ Ha); lia|exact Ha].
  - intros a Ha; apply filter_In in Ha as [_ Ha]; apply negb_true_iff in Ha.
    unfold h; rewrite (coeff_outside (S d) q B a) by (unfold B; lia || exact Ha); ring.
Qed.

(* the value of a polynomial as a germ is its value as a polynomial *)
Theorem poly_germ_eval (g : germ (J := multi_index (S d)) (E := E)) q :
  (forall a, germ_coeffs g a == T q a) -> forall (x : E^(S d)) Hx, germ_eval g x Hx == q.[x].
Proof.
  intros Hg x Hx. set (N0 := S (S d * pbound (S d) q)).
  set (v := germ_eval g x Hx). set (M := germ_bound g).
  assert (A : `|vsub v (q.[x])| <= 0).
  { apply le_of_inv2; intros m. set (k := Z.to_nat (Qceiling M)).
    pose proof (germ_eval_spec g x Hx (k + m + N0)) as S.
    rewrite (poly_germ_partial g q Hg x (k + m + N0)) in S by (unfold N0; lia).
    rewrite addC, add0. apply (le_trans _ _ _ S).
    assert (M0 : 0 <= (inject_Q M : R)) by (rewrite <- Q0; apply Qle, (germ_bound_nonneg g)).
    apply (le_trans _ (npow inv2 (k + m) * inject_Q M)).
    - apply mul_le_le_compat_pos; [apply npow_pos, inv2_pos|exact M0|apply npow_inv2_anti; lia|apply le_refl].
    - rewrite npow_plus, (mulC (npow inv2 k)), mulA.
      rewrite <- (mul1 (npow (inv2 : R) m)) at 2.
      apply mul_le_compat_pos; [apply npow_pos, inv2_pos|apply inv2_ceiling]. }
  assert (Z : vsub v (q.[x]) == vzero) by (apply norm_zero, le_anti_sym; [exact A|apply norm_nonneg]).
  transitivity (vadd (vsub v (q.[x])) (q.[x])).
  - unfold vsub. rewrite vaddA, (vaddC (vopp _)), vaddI, vadd0. reflexivity.
  - rewrite Z, vaddC, vadd0. reflexivity.
Qed.
End PolyGerm.
