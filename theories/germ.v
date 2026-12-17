(* Analytic germs.  A germ is given by its Hurwitz coefficients c_a (the derivatives
   at the center), a radius rho > 0 and a bound M on the weighted l1 norm
     ||c||_rho = sum_a |c_a| rho^|a| / a!  <=  M,
   so it represents h |-> sum_a c_a h^a / a!.  The norm is in Hurwitz form so that
   the formal theory (hurwitz.v, formalsolution.v) applies to the coefficients
   directly.  The index set is any graded index set (nat, N^d, ...) and the
   coefficients live in a normed space (e.g. R^d).  The bound is stated for every
   finite set of distinct indices, so no enumeration of the index set is needed. *)
From Stdlib Require Import ZArith QArith Qpower Qminmax Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple indexset hurwitz normedspace normedalgebra qpower listsum.
Import ListNotations.


Section Germ.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {J : Type} `{IndexSet J}.
Context {E : Type} `{NormedSpace (CR := CR) E}.

(* the Hurwitz weight rho^|a| / a! *)
Definition hurwitz_weight (rho : Q) (a : J) : Q :=
  (rho ^ Z.of_nat (degree a) / inject_Z (Z.of_nat (idx_fact a)))%Q.

Lemma hurwitz_weight_nonneg rho a : (0 <= rho)%Q -> (0 <= hurwitz_weight rho a)%Q.
Proof.
  intros Hr; unfold hurwitz_weight, Qdiv; apply Qmult_le_0_compat; [now apply Qpower_0_le|].
  apply Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia.
Qed.

Lemma hurwitz_weight_le rho rho' a :
  (0 <= rho')%Q -> (rho' <= rho)%Q -> (hurwitz_weight rho' a <= hurwitz_weight rho a)%Q.
Proof.
  intros Hr0 Hr; unfold hurwitz_weight, Qdiv.
  apply Qmult_le_compat_r; [now apply Qpower_nat_le_compat|].
  apply Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia.
Qed.

(* sum over a in L of |c_a| rho^|a| / a! *)
Definition weighted_sum (c : J -> E) (rho : Q) (L : list J) : R :=
  fold_right (fun a s => `|c a| * inject_Q (hurwitz_weight rho a) + s) 0 L.

(* ||c||_rho <= M *)
Definition l1_bounded (c : J -> E) (rho M : Q) : Prop :=
  forall L : list J, NoDup L -> weighted_sum c rho L <= inject_Q M.

Record germ := {
  germ_coeffs : J -> E;
  germ_radius : Q;
  germ_bound : Q;
  germ_radius_pos : (0 < germ_radius)%Q;
  germ_l1 : l1_bounded germ_coeffs germ_radius germ_bound
}.

(* each coefficient is bounded: |c_a| rho^|a| / a! <= M *)
Lemma l1_bounded_coeff c rho M a :
  l1_bounded c rho M -> `|c a| * inject_Q (hurwitz_weight rho a) <= inject_Q M.
Proof.
  intros Hb; specialize (Hb [a] ltac:(repeat constructor; auto)); simpl in Hb.
  rewrite add0 in Hb; exact Hb.
Qed.

Lemma weighted_sum_le c rho rho' L :
  (0 <= rho')%Q -> (rho' <= rho)%Q -> weighted_sum c rho' L <= weighted_sum c rho L.
Proof.
  intros Hr0 Hr; induction L as [|a L IH]; simpl; [apply le_refl|].
  apply le_le_plus_le; [|exact IH].
  apply mul_le_compat_pos; [apply norm_nonneg|].
  apply archimedean.Qle, hurwitz_weight_le; assumption.
Qed.

(* a smaller radius keeps the bound *)
Lemma l1_bounded_radius_le c rho rho' M :
  (0 <= rho')%Q -> (rho' <= rho)%Q -> l1_bounded c rho M -> l1_bounded c rho' M.
Proof.
  intros Hr0 Hr Hb L HL; eapply le_trans; [apply weighted_sum_le; eassumption|]; apply Hb, HL.
Qed.
(* ||f + g||_rho <= ||f||_rho + ||g||_rho *)
Lemma weighted_sum_add (f g : J -> E) rho L : (0 <= rho)%Q ->
  weighted_sum (fun a => vadd (f a) (g a)) rho L <= weighted_sum f rho L + weighted_sum g rho L.
Proof.
  intros Hr; induction L as [|a L IH]; simpl.
  - setoid_replace (0 + 0 : R) with (0 : R) by ring; apply le_refl.
  - assert (Hw : 0 <= inject_Q (hurwitz_weight rho a)).
    { rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hr. }
    setoid_replace (`|f a| * inject_Q (hurwitz_weight rho a) + weighted_sum f rho L
                    + (`|g a| * inject_Q (hurwitz_weight rho a) + weighted_sum g rho L))
      with ((`|f a| + `|g a|) * inject_Q (hurwitz_weight rho a)
            + (weighted_sum f rho L + weighted_sum g rho L)) by ring.
    apply le_le_plus_le; [|exact IH].
    rewrite (mulC _ (inject_Q _)), (mulC (_ + _) (inject_Q _)).
    apply mul_le_compat_pos; [exact Hw|apply norm_triangle].
Qed.

Lemma l1_bounded_add (f g : J -> E) rho A B : (0 <= rho)%Q ->
  l1_bounded f rho A -> l1_bounded g rho B -> l1_bounded (fun a => vadd (f a) (g a)) rho (A + B).
Proof.
  intros Hr Hf Hg L HL; eapply le_trans; [apply weighted_sum_add, Hr|].
  rewrite archimedean.Qplus; apply le_le_plus_le; [apply Hf|apply Hg]; exact HL.
Qed.

Lemma Qmin_pos r s : (0 < r)%Q -> (0 < s)%Q -> (0 < Qmin r s)%Q.
Proof. intros Hr Hs. apply Q.min_glb_lt; assumption. Qed.

(* both germs restricted to the smaller of their radii *)
Lemma germ_l1_min (f g : germ) :
  l1_bounded (germ_coeffs f) (Qmin (germ_radius f) (germ_radius g)) (germ_bound f) /\
  l1_bounded (germ_coeffs g) (Qmin (germ_radius f) (germ_radius g)) (germ_bound g).
Proof.
  pose proof (Qlt_le_weak _ _ (Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g))) as Hmin.
  split; (eapply l1_bounded_radius_le; [exact Hmin| |apply germ_l1]); [apply Q.le_min_l|apply Q.le_min_r].
Qed.

(* the sum of two germs, on the smaller radius, with the sum of the bounds *)
Definition germ_add (f g : germ) : germ := {|
  germ_coeffs := fun a => vadd (germ_coeffs f a) (germ_coeffs g a);
  germ_radius := Qmin (germ_radius f) (germ_radius g);
  germ_bound := germ_bound f + germ_bound g;
  germ_radius_pos := Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g);
  germ_l1 := l1_bounded_add _ _ _ _ _ (Qlt_le_weak _ _ (Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g)))
               (proj1 (germ_l1_min f g)) (proj2 (germ_l1_min f g)) |}.

End Germ.

(* The weighted l1 norm is compatible with the operations on real Hurwitz series:
   it is submultiplicative for the product, and partial derivatives satisfy a
   Cauchy estimate on a smaller radius. *)
Section GermOperations.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {J : Type} `{IndexSet J}.

(* along a split a = b + c with coefficient k:  k w(a) = w(b) w(c) *)
Lemma hurwitz_weight_split r a b c k : In (b, c, k) (splits a) ->
  (inject_Z (Z.of_nat k) * hurwitz_weight r a == hurwitz_weight r b * hurwitz_weight r c)%Q.
Proof.
  intros Hin; unfold hurwitz_weight.
  rewrite <- (splits_degree _ _ _ _ Hin), Qpower_nat_add, <- (splits_fact _ _ _ _ Hin).
  rewrite !Nat2Z.inj_mul, !inject_Z_mult.
  pose proof (idx_fact_pos b); pose proof (idx_fact_pos c); pose proof (idx_fact_pos a) as Ha.
  rewrite <- (splits_fact _ _ _ _ Hin) in Ha.
  assert (k <> 0%nat) by (intros ->; simpl in Ha; lia).
  field; repeat split; unfold Qeq; simpl; lia.
Qed.

(* |c_a| w(a) for real coefficients *)
Definition wterm (r : Q) (f : J -> R) (a : J) : R := abs (f a) * inject_Q (hurwitz_weight r a).

Lemma wterm_nonneg r f a : (0 <= r)%Q -> 0 <= wterm r f a.
Proof.
  intros Hr; unfold wterm; apply mul_pos_pos; [apply abs_nonneg|].
  rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hr.
Qed.

Lemma weighted_sum_lsum (f : J -> R) r L : weighted_sum f r L == lsum (wterm r f) L.
Proof. reflexivity. Qed.

(* the indices b and c appearing in the splits of the indices in L *)
Definition left_support (L : list J) : list J :=
  nodup idx_eq_dec (map fst (flat_map (fun a => map fst (splits a)) L)).
Definition right_support (L : list J) : list J :=
  nodup idx_eq_dec (map snd (flat_map (fun a => map fst (splits a)) L)).

(* |c_a| w(a) for coefficients in a normed space *)
Definition weight_term {E : Type} `{NormedSpace (CR := CR) E} (r : Q) (f : J -> E) (a : J) : R :=
  `|f a| * inject_Q (hurwitz_weight r a).

Lemma weight_term_nonneg {E : Type} `{NormedSpace (CR := CR) E} r (f : J -> E) a :
  (0 <= r)%Q -> 0 <= weight_term r f a.
Proof.
  intros Hr; unfold weight_term; apply mul_pos_pos; [apply norm_nonneg|].
  rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hr.
Qed.

Lemma weighted_sum_terms {E : Type} `{NormedSpace (CR := CR) E} (f : J -> E) r L :
  weighted_sum f r L == lsum (weight_term r f) L.
Proof. reflexivity. Qed.

Lemma weighted_sum_nonneg {E : Type} `{NormedSpace (CR := CR) E} (f : J -> E) r L :
  (0 <= r)%Q -> 0 <= weighted_sum f r L.
Proof. intros Hr; rewrite weighted_sum_terms; apply lsum_nonneg; intros; apply weight_term_nonneg, Hr. Qed.

(* The Hurwitz product with respect to a bilinear map beta : E1 x E2 -> E3 with
   |beta x y| <= |x| |y|:  (f * g)_a = sum over a = b + c of binom(a, b) beta(f_b, g_c).
   For E1 = E2 = E3 = R and beta = mul it is the product of real Hurwitz series. *)
Section Bilinear.
Context {E1 : Type} `{NormedSpace (CR := CR) E1}.
Context {E2 : Type} `{NormedSpace (CR := CR) E2}.
Context {E3 : Type} `{NormedSpace (CR := CR) E3}.
Variable beta : E1 -> E2 -> E3.
Hypothesis beta_bound : forall x y, `|beta x y| <= `|x| * `|y|.

Definition split_term (f : J -> E1) (g : J -> E2) (p : J * J * nat) : E3 :=
  vscale (inject_Q (inject_Z (Z.of_nat (snd p)))) (beta (f (fst (fst p))) (g (snd (fst p)))).

Definition bilinear_product (f : J -> E1) (g : J -> E2) (a : J) : E3 :=
  vsum_list (split_term f g) (splits a).

(* |(f g)_a| w(a) <= sum over the splits (b, c) of a of |f_b| w(b) |g_c| w(c) *)
Lemma bilinear_split_bound (f : J -> E1) (g : J -> E2) r a l : (0 <= r)%Q -> incl l (splits a) ->
  `|vsum_list (split_term f g) l| * inject_Q (hurwitz_weight r a)
  <= lsum (fun p => weight_term r f (fst p) * weight_term r g (snd p)) (map fst l).
Proof.
  intros Hr; assert (Hw : 0 <= inject_Q (hurwitz_weight r a)).
  { rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hr. }
  induction l as [|[[b c] k] l IH]; intros Hl; simpl.
  - rewrite norm_vzero.
    setoid_replace (0 * inject_Q (hurwitz_weight r a)) with (0 : R) by ring; apply le_refl.
  - rewrite (mulC _ (inject_Q _)).
    eapply le_trans; [apply (mul_le_compat_pos Hw (norm_triangle _ _))|].
    rewrite distrL; apply le_le_plus_le.
    + assert (HK : (0 : R) <= inject_Q (inject_Z (Z.of_nat k))).
      { rewrite <- Q0; apply archimedean.Qle; unfold QArith_base.Qle; simpl; lia. }
      assert (Hs : inject_Q (inject_Z (Z.of_nat k)) * inject_Q (hurwitz_weight r a)
                   == inject_Q (hurwitz_weight r b) * inject_Q (hurwitz_weight r c)).
      { rewrite <- !archimedean.Qmult; apply injectQ_proper.
        apply (hurwitz_weight_split r a b c k), Hl; left; reflexivity. }
      unfold split_term; simpl; rewrite norm_scale, (abs_pos _ HK).
      eapply le_trans; [exact (mul_le_compat_pos Hw (mul_le_compat_pos HK (beta_bound (f b) (g c))))|].
      unfold weight_term.
      setoid_replace (inject_Q (hurwitz_weight r a) * (inject_Q (inject_Z (Z.of_nat k)) * (`|f b| * `|g c|)))
        with (`|f b| * `|g c| * (inject_Q (inject_Z (Z.of_nat k)) * inject_Q (hurwitz_weight r a)))
        by ring.
      rewrite Hs; setoid_replace (`|f b| * `|g c| * (inject_Q (hurwitz_weight r b) * inject_Q (hurwitz_weight r c)))
        with (`|f b| * inject_Q (hurwitz_weight r b) * (`|g c| * inject_Q (hurwitz_weight r c))) by ring.
      apply le_refl.
    + rewrite mulC; apply IH; intros x Hx; apply Hl; right; exact Hx.
Qed.

(* the weighted sum of f g over L is bounded by a product of weighted sums of f and g *)
Lemma bilinear_weighted_sum (f : J -> E1) (g : J -> E2) r L : (0 <= r)%Q -> NoDup L ->
  weighted_sum (bilinear_product f g) r L
  <= weighted_sum f r (left_support L) * weighted_sum g r (right_support L).
Proof.
  intros Hr HL.
  set (P := flat_map (fun a => map fst (splits a)) L).
  set (h := fun p : J * J => weight_term r f (fst p) * weight_term r g (snd p)).
  assert (Hsum : weighted_sum (bilinear_product f g) r L <= lsum h P).
  { unfold P; clear HL; induction L as [|a L IH]; simpl; [apply le_refl|].
    rewrite lsum_app; apply le_le_plus_le; [|exact IH].
    apply bilinear_split_bound; [exact Hr|intros x Hx; exact Hx]. }
  assert (HP : NoDup P).
  { apply NoDup_flat_map_disjoint; [exact HL|intros; apply splits_nodup|].
    intros i j p _ _ Hi Hj.
    apply in_map_iff in Hi as [[[b c] k] [<- Hi]], Hj as [[[b' c'] k'] [Hb Hj]].
    simpl in Hb; injection Hb; intros; subst.
    apply splits_add in Hi, Hj; congruence. }
  assert (Hh : forall p, 0 <= h p)
    by (intros p; apply mul_pos_pos; apply weight_term_nonneg, Hr).
  eapply le_trans; [exact Hsum|].
  eapply le_trans; [apply (lsum_incl (pair_eq_dec idx_eq_dec idx_eq_dec) h Hh P
                            (list_prod (left_support L) (right_support L)) HP)|].
  { intros [b c] Hp; apply in_prod; apply nodup_In, in_map_iff; exists (b, c); auto. }
  unfold h; rewrite lsum_list_prod, <- !weighted_sum_terms; apply le_refl.
Qed.

(* ||f g||_rho <= ||f||_rho ||g||_rho *)
Theorem bilinear_l1_bounded (f : J -> E1) (g : J -> E2) r A B :
  l1_bounded f r A -> l1_bounded g r B -> (0 <= r)%Q -> l1_bounded (bilinear_product f g) r (A * B).
Proof.
  intros Hf Hg Hr L HL.
  eapply le_trans; [apply bilinear_weighted_sum; assumption|].
  rewrite archimedean.Qmult; apply mul_le_le_compat_pos.
  - apply weighted_sum_nonneg, Hr.
  - apply weighted_sum_nonneg, Hr.
  - apply Hf, NoDup_nodup.
  - apply Hg, NoDup_nodup.
Qed.
End Bilinear.

(* Hurwitz series over a commutative normed algebra: the product is the bilinear product
   for beta = mul, so the weighted norm is submultiplicative *)
Section AlgebraProduct.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Lemma l1_bounded_ext (c c' : J -> E) r M : (forall a, c a == c' a) -> l1_bounded c r M -> l1_bounded c' r M.
Proof.
  intros Ec Hc L HL. rewrite weighted_sum_terms.
  rewrite (lsum_ext _ (weight_term r c)); [rewrite <- weighted_sum_terms; apply Hc, HL|].
  intros a _. unfold weight_term. rewrite Ec. reflexivity.
Qed.

Lemma hurwitz_mul_bilinear (f g : J -> E) a : hurwitz_mul f g a == bilinear_product mul f g a.
Proof.
  unfold hurwitz_mul, bilinear_product; induction (splits a) as [|[[b c] k] l IH]; simpl; [apply alg_zero|].
  rewrite alg_add, IH. apply vadd_proper; [|reflexivity]. unfold split_term; simpl.
  rewrite ntimes_vscale, ntimes_inject. reflexivity.
Qed.

(* ||f g||_rho <= ||f||_rho ||g||_rho *)
Theorem hurwitz_mul_l1_bounded (f g : J -> E) r A B :
  l1_bounded f r A -> l1_bounded g r B -> (0 <= r)%Q -> l1_bounded (hurwitz_mul f g) r (A * B).
Proof.
  intros Hf Hg Hr. apply (l1_bounded_ext (bilinear_product mul f g)).
  - intros a. symmetry. apply hurwitz_mul_bilinear.
  - apply bilinear_l1_bounded; [apply norm_mul|exact Hf|exact Hg|exact Hr].
Qed.

(* the product of two germs, on the smaller radius, with the product of the bounds *)
Definition germ_mul (f g : germ (J := J) (E := E)) : germ (J := J) (E := E) := {|
  germ_coeffs := hurwitz_mul (germ_coeffs f) (germ_coeffs g);
  germ_radius := Qmin (germ_radius f) (germ_radius g);
  germ_bound := germ_bound f * germ_bound g;
  germ_radius_pos := Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g);
  germ_l1 := hurwitz_mul_l1_bounded _ _ _ _ _ (proj1 (germ_l1_min f g)) (proj2 (germ_l1_min f g))
               (Qlt_le_weak _ _ (Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g))) |}.
End AlgebraProduct.


(* the indices a + e_i, a in Ls i, i < idx_dim *)
Definition shifted_pairs (Ls : nat -> list J) : list (J * nat) :=
  flat_map (fun i => map (fun a => (idx_add a (idx_unit i), i)) (Ls i)) (seq 0 idx_dim).
Definition cauchy_support (Ls : nat -> list J) : list J :=
  nodup idx_eq_dec (map fst (shifted_pairs Ls)).

(* the weight of b - e_i at radius r', written in terms of b *)
Definition shifted_weight (r' : Q) (p : J * nat) : Q :=
  (r' ^ Z.of_nat (pred (degree (fst p))) * inject_Z (Z.of_nat (idx_coord (snd p) (fst p)))
   / inject_Z (Z.of_nat (idx_fact (fst p))))%Q.

Lemma shifted_weight_eq r' i a : (i < idx_dim)%nat ->
  (hurwitz_weight r' a == shifted_weight r' (idx_add a (idx_unit i), i))%Q.
Proof.
  intros Hi; unfold hurwitz_weight, shifted_weight; simpl.
  rewrite degree_add_unit, fact_add_unit, coord_add_unit by exact Hi; simpl pred.
  pose proof (idx_fact_pos a).
  rewrite Nat2Z.inj_mul, inject_Z_mult.
  field; split; unfold Qeq; simpl; lia.
Qed.

Lemma shifted_weight_sum r' b :
  (fold_right (fun i s => shifted_weight r' (b, i) + s)%Q 0%Q (seq 0 idx_dim)
   == r' ^ Z.of_nat (pred (degree b)) * inject_Z (Z.of_nat (degree b))
      / inject_Z (Z.of_nat (idx_fact b)))%Q.
Proof.
  assert (G : forall l, (fold_right (fun i s => shifted_weight r' (b, i) + s)%Q 0%Q l
    == r' ^ Z.of_nat (pred (degree b))
       * inject_Z (Z.of_nat (fold_right plus 0%nat (map (fun i => idx_coord i b) l)))
       / inject_Z (Z.of_nat (idx_fact b)))%Q).
  { intros l; unfold shifted_weight; simpl; induction l as [|i l IH]; simpl.
    - unfold Qdiv; ring.
    - rewrite IH, Nat2Z.inj_add, inject_Z_plus; unfold Qdiv; ring. }
  rewrite G, coord_sum; reflexivity.
Qed.

(* The partial derivatives of a series with values in a normed space: shifts. *)
Section Shift.
Context {E : Type} `{NormedSpace (CR := CR) E}.

Definition series_shift (i : nat) (f : J -> E) : J -> E :=
  fun a => if Nat.ltb i idx_dim then f (idx_add a (idx_unit i)) else vzero.

(* Cauchy estimate:  (r - r') sum_i ||d_i q||_r' <= ||q||_r, on lists *)
Lemma cauchy_estimate (q : J -> E) r r' (Ls : nat -> list J) :
  (0 <= r')%Q -> (r' <= r)%Q -> (forall i, NoDup (Ls i)) ->
  inject_Q (r - r') * lsum (fun i => weighted_sum (series_shift i q) r' (Ls i)) (seq 0 idx_dim)
  <= weighted_sum q r (cauchy_support Ls).
Proof.
  intros Hr0 Hr1 HL.
  set (g := fun p : J * nat => `|q (fst p)| * inject_Q (shifted_weight r' p)).
  assert (Hg : forall p, 0 <= g p).
  { intros [b i]; unfold g, shifted_weight; apply mul_pos_pos; [apply norm_nonneg|].
    rewrite <- Q0; apply archimedean.Qle; simpl.
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [apply Qpow_nonneg, Hr0|]|].
    - unfold QArith_base.Qle; simpl; lia.
    - apply Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia. }
  (* the double sum is a sum over the shifted pairs *)
  assert (Esum : lsum (fun i => weighted_sum (series_shift i q) r' (Ls i)) (seq 0 idx_dim)
              == lsum g (shifted_pairs Ls)).
  { unfold shifted_pairs; rewrite lsum_flat_map; apply lsum_ext; intros i Hi.
    apply in_seq in Hi; rewrite weighted_sum_terms, lsum_map; apply lsum_ext; intros a _.
    unfold weight_term, g, series_shift; simpl; rewrite (proj2 (Nat.ltb_lt i idx_dim)) by lia.
    rewrite (shifted_weight_eq r' i a) by lia; reflexivity. }
  (* the shifted pairs are distinct *)
  assert (HP : NoDup (shifted_pairs Ls)).
  { apply NoDup_flat_map_disjoint; [apply seq_NoDup| |].
    - intros i Hi; apply in_seq in Hi.
      apply NoDup_map_NoDup_ForallPairs; [|apply HL].
      intros a b _ _ E'; injection E'; intros E''; apply (add_unit_inj i); [lia|exact E''].
    - intros i j p _ _ Hi Hj.
      apply in_map_iff in Hi as [a [<- _]], Hj as [b [Hb _]]; injection Hb; intros; lia. }
  assert (Hincl : incl (shifted_pairs Ls) (list_prod (cauchy_support Ls) (seq 0 idx_dim))).
  { intros [b i] Hp; apply in_prod.
    - apply nodup_In, in_map_iff; exists (b, i); auto.
    - unfold shifted_pairs in Hp; apply in_flat_map in Hp as [j [Hj Hp]].
      apply in_map_iff in Hp as [a [Ha _]]; injection Ha; intros; subst; exact Hj. }
  rewrite Esum.
  assert (Hr : 0 <= inject_Q (r - r')).
  { rewrite <- Q0; apply archimedean.Qle; lra. }
  pose proof (lsum_incl (pair_eq_dec idx_eq_dec Nat.eq_dec) g Hg _ _ HP Hincl) as Hle.
  eapply le_trans; [exact (mul_le_compat_pos Hr Hle)|].
  rewrite lsum_list_prod_nested, lsum_mul_l, weighted_sum_terms; apply lsum_le; intros b _.
  unfold g, weight_term; simpl.
  setoid_replace (lsum (fun i => `|q b| * inject_Q (shifted_weight r' (b, i))) (seq 0 idx_dim))
    with (`|q b| * lsum (fun i => inject_Q (shifted_weight r' (b, i))) (seq 0 idx_dim))
    by (rewrite lsum_mul_l; reflexivity).
  rewrite lsum_inject_Q, shifted_weight_sum.
  setoid_replace (inject_Q (r - r') * (`|q b| * inject_Q (r' ^ Z.of_nat (pred (degree b))
      * inject_Z (Z.of_nat (degree b)) / inject_Z (Z.of_nat (idx_fact b)))))
    with (`|q b| * (inject_Q (r' ^ Z.of_nat (pred (degree b)) * inject_Z (Z.of_nat (degree b))
      / inject_Z (Z.of_nat (idx_fact b))) * inject_Q (r - r'))) by ring.
  rewrite <- archimedean.Qmult.
  apply mul_le_compat_pos; [apply norm_nonneg|]; apply archimedean.Qle.
  unfold hurwitz_weight, Qdiv.
  apply (Qle_trans _ ((r - r') * inject_Z (Z.of_nat (degree b)) * r' ^ Z.of_nat (pred (degree b))
                      * / inject_Z (Z.of_nat (idx_fact b)))).
  - apply Qle_lteq; right; ring.
  - apply Qmult_le_compat_r; [apply Qpow_diff_pred; assumption|].
    apply Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia.
Qed.
End Shift.

(* Bounds for series with coefficients in a commutative normed algebra E. *)
Section AlgebraBounds.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Lemma weighted_sum_ext (c c' : J -> E) r L : (forall a, c a == c' a) ->
  weighted_sum c r L == weighted_sum c' r L.
Proof.
  intros Ec; rewrite !weighted_sum_terms; apply lsum_ext; intros a _; unfold weight_term.
  rewrite Ec; reflexivity.
Qed.

Lemma hurwitz_mul_weighted_sum (f g : J -> E) r L : (0 <= r)%Q -> NoDup L ->
  weighted_sum (hurwitz_mul f g) r L
  <= weighted_sum f r (left_support L) * weighted_sum g r (right_support L).
Proof.
  intros Hr HL; rewrite (weighted_sum_ext _ _ r L (hurwitz_mul_bilinear f g)).
  apply (bilinear_weighted_sum mul norm_mul); assumption.
Qed.

(* finite sums in E *)
Definition asum {X} (h : X -> E) (l : list X) : E := fold_right (fun x s => h x + s) 0 l.

Lemma norm_asum {X} (h : X -> E) l : `|asum h l| <= lsum (fun x => `|h x|) l.
Proof.
  induction l as [|x l IH]; simpl.
  - rewrite alg_zero, norm_vzero; apply le_refl.
  - rewrite alg_add; eapply le_trans; [apply norm_triangle|].
    apply le_le_plus_le; [apply le_refl|exact IH].
Qed.

Lemma weighted_sum_asum_le {X} (h : X -> J -> E) l r L : (0 <= r)%Q ->
  weighted_sum (fun a => asum (fun x => h x a) l) r L <= lsum (fun x => weighted_sum (h x) r L) l.
Proof.
  intros Hr; rewrite weighted_sum_terms.
  setoid_replace (lsum (fun x => weighted_sum (h x) r L) l)
    with (lsum (fun x => lsum (weight_term r (h x)) L) l)
    by (apply lsum_ext; intros; apply weighted_sum_terms).
  rewrite lsum_swap; apply lsum_le; intros a _; unfold weight_term.
  assert (Hw : 0 <= inject_Q (hurwitz_weight r a)).
  { rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hr. }
  rewrite (mulC _ (inject_Q _)).
  eapply le_trans; [exact (mul_le_compat_pos Hw (norm_asum (fun x => h x a) l))|].
  rewrite lsum_mul_l; apply lsum_le; intros x _; rewrite mulC; apply le_refl.
Qed.

Lemma l1_bounded_bound_le (c : J -> E) r M M' : (M <= M')%Q -> l1_bounded c r M -> l1_bounded c r M'.
Proof. intros HM Hc L HL; eapply le_trans; [apply Hc, HL|apply archimedean.Qle, HM]. Qed.

(* at radius 0 the norm is the norm of the constant coefficient *)
Lemma l1_bounded_head (c : J -> E) M : l1_bounded c 0 M -> `|c idx0| <= inject_Q M.
Proof.
  intros Hc; pose proof (l1_bounded_coeff c 0 M idx0 Hc) as H1.
  unfold hurwitz_weight in H1; rewrite degree_idx0, fact_idx0 in H1.
  setoid_replace (inject_Q (0 ^ Z.of_nat 0 / inject_Z (Z.of_nat 1))) with (1 : R) in H1
    by (rewrite <- archimedean.Q1; apply injectQ_proper; reflexivity).
  rewrite mul1 in H1; exact H1.
Qed.

Lemma hurwitz_pdiff_shift (q : J -> E) i a : hurwitz_pdiff i q a == series_shift i q a.
Proof. unfold hurwitz_pdiff, series_shift; destruct (Nat.ltb i idx_dim); [reflexivity|apply alg_zero]. Qed.

(* the Cauchy estimate for Hurwitz series *)
Lemma hurwitz_cauchy_estimate (q : J -> E) r r' (Ls : nat -> list J) :
  (0 <= r')%Q -> (r' <= r)%Q -> (forall i, NoDup (Ls i)) ->
  inject_Q (r - r') * lsum (fun i => weighted_sum (hurwitz_pdiff i q) r' (Ls i)) (seq 0 idx_dim)
  <= weighted_sum q r (cauchy_support Ls).
Proof.
  intros Hr0 Hr1 HL.
  setoid_replace (lsum (fun i => weighted_sum (hurwitz_pdiff i q) r' (Ls i)) (seq 0 idx_dim))
    with (lsum (fun i => weighted_sum (series_shift i q) r' (Ls i)) (seq 0 idx_dim))
    by (apply lsum_ext; intros i _; apply weighted_sum_ext, hurwitz_pdiff_shift).
  apply cauchy_estimate; assumption.
Qed.
End AlgebraBounds.

End GermOperations.
