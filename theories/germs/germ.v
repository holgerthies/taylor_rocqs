(*
   Analytic germs

   A germ is given by its Hurwitz coefficients c_a, i.e. its derivatives at the center,
   a rational radius rho > 0 and a rational bound M on the weighted l1 norm, the sum of
   |c_a| rho^|a| / a!. The coefficients lie in a normed space E.

   Definitions:
     lsum h l == the sum of h over the list l
     weighted_sum == the sum of |c_a| rho^|a| / a! over a list of indices
     l1_bounded c rho M == the weighted l1 norm of c is at most M, i.e. this holds for
         the sum over every finite set of indices
     germ == coefficients germ_coeffs, radius germ_radius and bound germ_bound
     germ_add, germ_mul == sum and product, on the smaller radius
     bilinear_product == the Hurwitz product for a bilinear map
     germ_partial g x N == the partial sum of g at x of degree < N
     in_half_radius g x == |x_i| <= rho / 2 for all i
     germ_eval g x Hx == the value of g at such a point x
     analytic_on D f == around every point c of D, f is given on D by a germ g, i.e.
         f(x) = g(x - c) for |x_i - c_i| <= rho / 2; here f : K^d -> E for a normed
         algebra K and a complete space E

   Main results:
     hurwitz_mul_l1_bounded : the weighted l1 norm is submultiplicative
     cauchy_estimate : the Cauchy estimate for the partial derivatives on a smaller
         radius
     germ_eval_spec : the partial sum of degree < N is within M 2^-N of the value
     germ_eval_bound : the value is bounded by M
     germ_eval_lipschitz : the value is Lipschitz in x with constant M / rho
     germ_eval_unique : a point within C 2^-N of every partial sum is the value
     germ_eval_add, germ_eval_mul : (f + g)(x) = f(x) + g(x) and (f g)(x) = f(x) g(x)
*)
From Stdlib Require Import Permutation Qminmax ZArith QArith Qpower Qround Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers multiindex hurwitz normedspace.
Import ListNotations.

(** * Finite sums over lists *)
Section SemiRingSum.
Context `{A_semiRing : SemiRing}.
Add Ring SRing: (ComSemiRingTheory (A := A)).
Local Open Scope algebra_scope.

Definition lsum {X} (h : X -> A) (l : list X) : A := fold_right (fun x s => h x + s) 0 l.

Lemma lsum_app {X} (h : X -> A) l1 l2 : lsum h (l1 ++ l2) == lsum h l1 + lsum h l2.
Proof. induction l1 as [|x l1 IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma lsum_map {X Y} (h : Y -> A) (m : X -> Y) l : lsum h (map m l) == lsum (fun x => h (m x)) l.
Proof. induction l as [|x l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma lsum_mul_l {X} (h : X -> A) x l : x * lsum h l == lsum (fun y => x * h y) l.
Proof. induction l as [|y l IH]; simpl; [ring | rewrite <- IH; ring]. Qed.

Lemma lsum_list_prod {X Y} (F : X -> A) (G : Y -> A) L1 L2 :
  lsum (fun p => F (fst p) * G (snd p)) (list_prod L1 L2) == lsum F L1 * lsum G L2.
Proof.
  induction L1 as [|x L1 IH]; simpl; [ring|].
  rewrite lsum_app, IH, lsum_map; simpl; rewrite <- lsum_mul_l; ring.
Qed.

Lemma lsum_perm {X} (h : X -> A) l l' : Permutation l l' -> lsum h l == lsum h l'.
Proof.
  induction 1; simpl; [reflexivity|rewrite IHPermutation; reflexivity|ring|].
  rewrite IHPermutation1, IHPermutation2; reflexivity.
Qed.

Lemma lsum_zero {X} (h : X -> A) l : (forall x, In x l -> h x == 0) -> lsum h l == 0.
Proof.
  induction l as [|x l IH]; intros Hz; simpl; [reflexivity|].
  rewrite Hz by (simpl; auto). rewrite IH by (intros y Hy; apply Hz; simpl; auto). ring.
Qed.

Lemma lsum_ext {X} (h h' : X -> A) l : (forall x, In x l -> h x == h' x) -> lsum h l == lsum h' l.
Proof.
  induction l as [|x l IH]; intros E; simpl; [reflexivity|].
  rewrite (E x (or_introl eq_refl)), IH; [reflexivity|intros y Hy; apply E; right; exact Hy].
Qed.

Lemma lsum_flat_map {X Y} (h : Y -> A) (m : X -> list Y) l :
  lsum h (flat_map m l) == lsum (fun x => lsum h (m x)) l.
Proof. induction l as [|x l IH]; simpl; [reflexivity|rewrite lsum_app, IH; reflexivity]. Qed.

Lemma lsum_list_prod_nested {X Y} (h : X * Y -> A) L1 L2 :
  lsum h (list_prod L1 L2) == lsum (fun x => lsum (fun y => h (x, y)) L2) L1.
Proof. induction L1 as [|x L1 IH]; simpl; [reflexivity|rewrite lsum_app, IH, lsum_map; reflexivity]. Qed.

Lemma lsum_swap {X Y} (h : X -> Y -> A) l1 l2 :
  lsum (fun x => lsum (fun y => h x y) l2) l1 == lsum (fun y => lsum (fun x => h x y) l1) l2.
Proof.
  induction l1 as [|x l1 IH]; simpl.
  - induction l2 as [|y l2 IH2]; simpl; [reflexivity|rewrite <- IH2; ring].
  - rewrite IH; clear IH; induction l2 as [|y l2 IH2]; simpl; [ring|rewrite <- IH2; ring].
Qed.
Lemma lsum_filter {X} (h : X -> A) (f : X -> bool) l :
  lsum h l == lsum h (filter f l) + lsum h (filter (fun x => negb (f x)) l).
Proof. induction l as [|x l IH]; simpl; [ring|]; destruct (f x); simpl; rewrite IH; ring. Qed.
End SemiRingSum.

Section ListSum.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma lsum_nonneg {X} (h : X -> R) l : (forall x, 0 <= h x) -> 0 <= lsum h l.
Proof.
  intros Hh; induction l as [|x l IH]; simpl; [apply le_refl|].
  rewrite <- (add0 0) at 1; apply le_le_plus_le; auto.
Qed.

Section Remove.
Context {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (h : X -> R).
Hypothesis h_nonneg : forall x, 0 <= h x.

Lemma lsum_remove_le p l : lsum h (remove dec p l) <= lsum h l.
Proof.
  induction l as [|q l IH]; simpl; [apply le_refl|].
  destruct (dec p q) as [->|Hne]; simpl.
  - rewrite <- (add0 (lsum h (remove dec q l))), addC.
    apply le_le_plus_le; auto.
  - apply le_le_plus_le; [apply le_refl|exact IH].
Qed.

Lemma lsum_remove_in p l : In p l -> h p + lsum h (remove dec p l) <= lsum h l.
Proof.
  induction l as [|q l IH]; simpl; [tauto|]; intros Hin.
  destruct (dec p q) as [->|Hne]; simpl.
  - apply le_le_plus_le; [apply le_refl|apply lsum_remove_le].
  - destruct Hin as [->|Hin]; [congruence|].
    setoid_replace (h p + (h q + lsum h (remove dec p l)))
      with (h q + (h p + lsum h (remove dec p l))) by ring.
    apply le_le_plus_le; [apply le_refl|auto].
Qed.

Lemma lsum_incl P Q : NoDup P -> incl P Q -> lsum h P <= lsum h Q.
Proof.
  revert Q; induction P as [|p P IH]; intros Q HP Hi; simpl.
  - apply lsum_nonneg, h_nonneg.
  - inversion HP as [|? ? Hp HP']; subst.
    eapply le_trans; [|apply (lsum_remove_in p), Hi; left; reflexivity].
    apply le_le_plus_le; [apply le_refl|apply IH; auto].
    intros x Hx; apply in_in_remove; [intros ->; contradiction|apply Hi; right; exact Hx].
Qed.
End Remove.

Definition pair_eq_dec {X Y} (dx : forall a b : X, {a = b} + {a <> b})
  (dy : forall a b : Y, {a = b} + {a <> b}) (p q : X * Y) : {p = q} + {p <> q}.
Proof. decide equality. Defined.

Lemma lsum_le {X} (h h' : X -> R) l : (forall x, In x l -> h x <= h' x) -> lsum h l <= lsum h' l.
Proof.
  induction l as [|x l IH]; intros E; simpl; [apply le_refl|].
  apply le_le_plus_le; [apply E; left; reflexivity|apply IH; intros y Hy; apply E; right; exact Hy].
Qed.

Lemma lsum_add {X} (h h' : X -> R) l : lsum (fun x => h x + h' x) l == lsum h l + lsum h' l.
Proof. induction l as [|y l IH]; cbn [lsum fold_right]; [ring|]. fold (lsum (fun x => h x + h' x) l) (lsum h l) (lsum h' l). rewrite IH. ring. Qed.

Lemma lsum_const {X} (l : list X) (x : R) : lsum (fun _ => x) l == inject_Q (qnat (length l)) * x.
Proof.
  induction l as [|y l IH]; cbn [lsum fold_right length].
  - setoid_replace (inject_Q (qnat 0)) with (0 : R) by (rewrite <- Q0; apply injectQ_proper; reflexivity). ring.
  - fold (lsum (fun _ : X => x) l). rewrite IH, (injectQ_proper _ _ (qnat_S _)), archimedean.Qplus, Q1. ring.
Qed.

Lemma lsum_inject_Q {X} (c : X -> Q) l :
  lsum (fun x => inject_Q (c x)) l == inject_Q (fold_right (fun x s => c x + s)%Q 0%Q l).
Proof. induction l as [|x l IH]; simpl; [rewrite Q0; reflexivity|rewrite IH, archimedean.Qplus; reflexivity]. Qed.

End ListSum.

(** * Germs *)

Section Germ.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {J : Type} `{IndexSet J}.
Context {E : Type} `{NormedSpace (CR := CR) E}.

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

Definition weighted_sum (c : J -> E) (rho : Q) (L : list J) : R :=
  fold_right (fun a s => `|c a| * inject_Q (hurwitz_weight rho a) + s) 0 L.

Definition l1_bounded (c : J -> E) (rho M : Q) : Prop :=
  forall L : list J, NoDup L -> weighted_sum c rho L <= inject_Q M.

Record germ := {
  germ_coeffs : J -> E;
  germ_radius : Q;
  germ_bound : Q;
  germ_radius_pos : (0 < germ_radius)%Q;
  (* the sum of |f_a| rho^|a| / a! over any finite list of distinct a is at most M *)
  germ_l1 : forall L : list J, NoDup L ->
    lsum (fun a => `|germ_coeffs a| * inject_Q (germ_radius ^ Z.of_nat (degree a) / inject_Z (Z.of_nat (idx_fact a)))) L
      <= inject_Q germ_bound
}.

Lemma germ_bounded (g : germ) : l1_bounded (germ_coeffs g) (germ_radius g) (germ_bound g).
Proof. exact (germ_l1 g). Qed.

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

Lemma l1_bounded_radius_le c rho rho' M :
  (0 <= rho')%Q -> (rho' <= rho)%Q -> l1_bounded c rho M -> l1_bounded c rho' M.
Proof.
  intros Hr0 Hr Hb L HL; eapply le_trans; [apply weighted_sum_le; eassumption|]; apply Hb, HL.
Qed.
Lemma weighted_sum_add (f g : J -> E) rho L : (0 <= rho)%Q ->
  weighted_sum (fun a => (f a + g a)%V) rho L <= weighted_sum f rho L + weighted_sum g rho L.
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
  l1_bounded f rho A -> l1_bounded g rho B -> l1_bounded (fun a => (f a + g a)%V) rho (A + B).
Proof.
  intros Hr Hf Hg L HL; eapply le_trans; [apply weighted_sum_add, Hr|].
  rewrite archimedean.Qplus; apply le_le_plus_le; [apply Hf|apply Hg]; exact HL.
Qed.

Lemma Qmin_pos r s : (0 < r)%Q -> (0 < s)%Q -> (0 < Qmin r s)%Q.
Proof. intros Hr Hs. apply Q.min_glb_lt; assumption. Qed.

Lemma germ_l1_min (f g : germ) :
  l1_bounded (germ_coeffs f) (Qmin (germ_radius f) (germ_radius g)) (germ_bound f) /\
  l1_bounded (germ_coeffs g) (Qmin (germ_radius f) (germ_radius g)) (germ_bound g).
Proof.
  pose proof (Qlt_le_weak _ _ (Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g))) as Hmin.
  split; (eapply l1_bounded_radius_le; [exact Hmin| |apply germ_bounded]); [apply Q.le_min_l|apply Q.le_min_r].
Qed.

Lemma germ_add_l1 (f g : germ) : l1_bounded (fun a => (germ_coeffs f a + germ_coeffs g a)%V)
  (Qmin (germ_radius f) (germ_radius g)) (germ_bound f + germ_bound g).
Proof.
  destruct (germ_l1_min f g) as [Hf Hg].
  exact (l1_bounded_add _ _ _ _ _ (Qlt_le_weak _ _ (Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g))) Hf Hg).
Qed.

Definition germ_add (f g : germ) : germ := {|
  germ_coeffs := fun a => (germ_coeffs f a + germ_coeffs g a)%V;
  germ_radius := Qmin (germ_radius f) (germ_radius g);
  germ_bound := germ_bound f + germ_bound g;
  germ_radius_pos := Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g);
  germ_l1 := germ_add_l1 f g |}.

End Germ.

(** * The norm of products and derivatives *)
Section GermOperations.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {J : Type} `{IndexSet J}.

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

Lemma splits_pairs_nodup (L : list J) : NoDup L -> NoDup (flat_map (fun a => map fst (splits a)) L).
Proof.
  intros HL. apply NoDup_flat_map_disjoint; [exact HL|intros; apply splits_nodup|].
  intros i j p _ _ Hi Hj.
  apply in_map_iff in Hi as [[[b c] k] [<- Hi]], Hj as [[[b' c'] k'] [Hb Hj]].
  simpl in Hb; injection Hb; intros; subst. apply splits_add in Hi, Hj; congruence.
Qed.

Definition left_support (L : list J) : list J :=
  nodup idx_eq_dec (map fst (flat_map (fun a => map fst (splits a)) L)).
Definition right_support (L : list J) : list J :=
  nodup idx_eq_dec (map snd (flat_map (fun a => map fst (splits a)) L)).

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

Section Bilinear.
Context {E1 : Type} `{NormedSpace (CR := CR) E1}.
Context {E2 : Type} `{NormedSpace (CR := CR) E2}.
Context {E3 : Type} `{NormedSpace (CR := CR) E3}.
Variable beta : E1 -> E2 -> E3.
Hypothesis beta_bound : forall x y, `|beta x y| <= `|x| * `|y|.

Definition split_term (f : J -> E1) (g : J -> E2) (p : J * J * nat) : E3 :=
  (inject_Q (inject_Z (Z.of_nat (snd p))) *: beta (f (fst (fst p))) (g (snd (fst p))))%V.

Definition bilinear_product (f : J -> E1) (g : J -> E2) (a : J) : E3 :=
  vsum_list (split_term f g) (splits a).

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
  assert (HP : NoDup P) by apply splits_pairs_nodup, HL.
  assert (Hh : forall p, 0 <= h p)
    by (intros p; apply mul_pos_pos; apply weight_term_nonneg, Hr).
  eapply le_trans; [exact Hsum|].
  eapply le_trans; [apply (lsum_incl (pair_eq_dec idx_eq_dec idx_eq_dec) h Hh P
                            (list_prod (left_support L) (right_support L)) HP)|].
  { intros [b c] Hp; apply in_prod; apply nodup_In, in_map_iff; exists (b, c); auto. }
  unfold h; rewrite lsum_list_prod, <- !weighted_sum_terms; apply le_refl.
Qed.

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

Theorem hurwitz_mul_l1_bounded (f g : J -> E) r A B :
  l1_bounded f r A -> l1_bounded g r B -> (0 <= r)%Q -> l1_bounded (hurwitz_mul f g) r (A * B).
Proof.
  intros Hf Hg Hr. apply (l1_bounded_ext (bilinear_product mul f g)).
  - intros a. symmetry. apply hurwitz_mul_bilinear.
  - apply bilinear_l1_bounded; [apply norm_mul|exact Hf|exact Hg|exact Hr].
Qed.

Lemma germ_mul_l1 (f g : germ (J := J) (E := E)) : l1_bounded (hurwitz_mul (germ_coeffs f) (germ_coeffs g))
  (Qmin (germ_radius f) (germ_radius g)) (germ_bound f * germ_bound g).
Proof.
  destruct (germ_l1_min f g) as [Hf Hg].
  exact (hurwitz_mul_l1_bounded _ _ _ _ _ Hf Hg (Qlt_le_weak _ _ (Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g)))).
Qed.

Definition germ_mul (f g : germ (J := J) (E := E)) : germ (J := J) (E := E) := {|
  germ_coeffs := hurwitz_mul (germ_coeffs f) (germ_coeffs g);
  germ_radius := Qmin (germ_radius f) (germ_radius g);
  germ_bound := germ_bound f * germ_bound g;
  germ_radius_pos := Qmin_pos _ _ (germ_radius_pos f) (germ_radius_pos g);
  germ_l1 := germ_mul_l1 f g |}.
End AlgebraProduct.

Definition shifted_pairs (Ls : nat -> list J) : list (J * nat) :=
  flat_map (fun i => map (fun a => (idx_add a (idx_unit i), i)) (Ls i)) (seq 0 idx_dim).
Definition cauchy_support (Ls : nat -> list J) : list J :=
  nodup idx_eq_dec (map fst (shifted_pairs Ls)).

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

Section Shift.
Context {E : Type} `{NormedSpace (CR := CR) E}.

Definition series_shift (i : nat) (f : J -> E) : J -> E :=
  fun a => if Nat.ltb i idx_dim then f (idx_add a (idx_unit i)) else 0%V.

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
  assert (Esum : lsum (fun i => weighted_sum (series_shift i q) r' (Ls i)) (seq 0 idx_dim)
              == lsum g (shifted_pairs Ls)).
  { unfold shifted_pairs; rewrite lsum_flat_map; apply lsum_ext; intros i Hi.
    apply in_seq in Hi; rewrite weighted_sum_terms, lsum_map; apply lsum_ext; intros a _.
    unfold weight_term, g, series_shift; simpl; rewrite (proj2 (Nat.ltb_lt i idx_dim)) by lia.
    rewrite (shifted_weight_eq r' i a) by lia; reflexivity. }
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

(** * Evaluation of germs *)

Section GermEval.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {J : Type} `{IndexSet J}.
Context {K : Type} `{NormedAlgebra (CR := CR) K}.
Context {E : Type} `{BanachSpace (CR := CR) E} `{!NormedModule (CR := CR) K E}.
Local Notation point := (K ^ (idx_dim (J := J))).

Fixpoint act_mono (d : nat) (f : nat -> K) : multi_index d -> E -> E :=
  match d return multi_index d -> E -> E with
  | O => fun _ y => y
  | S d' => fun a y => act_pow (f 0%nat) (fst a) (act_mono d' (fun i => f (S i)) (snd a) y)
  end.

Lemma act_mono_zero d (f : nat -> K) y : act_mono d f (mi0 d) y == y.
Proof. revert f; induction d as [|d IH]; intros f; simpl; [reflexivity|]. apply IH. Qed.

Lemma act_mono_scale d (f : nat -> K) (b : multi_index d) (c : R) y :
  (act_mono d f b (c *: y) == c *: act_mono d f b y)%V.
Proof.
  revert f; induction d as [|d IH]; intros f; simpl; [reflexivity|].
  rewrite (act_pow_proper _ _ _ _ (IH _ _)). apply act_pow_vscale.
Qed.

Lemma act_mono_proper d (f f' : nat -> K) (a : multi_index d) y y' :
  (forall i, (i < d)%nat -> f i == f' i) -> y == y' -> act_mono d f a y == act_mono d f' a y'.
Proof.
  revert f f'; induction d as [|d IH]; intros f f' Ef Ey; simpl; [exact Ey|].
  rewrite (act_pow_proper_k _ _ _ _ (Ef 0%nat ltac:(lia))). apply act_pow_proper, IH; [|exact Ey].
  intros i Hi. apply Ef. lia.
Qed.

Lemma act_mono_add d (f : nat -> K) (a : multi_index d) y z :
  (act_mono d f a (y + z) == act_mono d f a y + act_mono d f a z)%V.
Proof.
  revert f; induction d as [|d IH]; intros f; simpl; [reflexivity|].
  rewrite (act_pow_proper _ _ _ _ (IH _ _)). apply act_pow_vadd.
Qed.

Lemma act_mono_vzero d (f : nat -> K) (a : multi_index d) : act_mono d f a 0%V == (0%V : E).
Proof.
  revert f; induction d as [|d IH]; intros f; simpl; [reflexivity|].
  rewrite (act_pow_proper _ _ _ _ (IH _ _)). apply act_pow_vzero.
Qed.

Lemma act_mono_bound d f a y s : 0 <= s -> (forall i, (i < d)%nat -> `|f i| <= s) ->
  `|act_mono d f a y| <= npow s (mi_degree d a) * `|y|.
Proof.
  revert f; induction d as [|d IH]; intros f Hs Hf; simpl.
  - rewrite mulC, mul1; apply le_refl.
  - eapply le_trans; [apply act_pow_bound; [exact Hs|apply Hf; lia]|].
    rewrite npow_plus, mulA. apply mul_le_compat_pos; [apply npow_pos, Hs|].
    apply IH; [exact Hs|intros i Hi; apply Hf; lia].
Qed.

(* 1 / a!, with the factorial computed in binary *)
Fixpoint factZ (n : nat) : Z := match n with O => 1%Z | S k => (Z.of_nat n * factZ k)%Z end.
Fixpoint mi_factZ d : multi_index d -> Z :=
  match d with O => fun _ => 1%Z | S d' => fun a => (factZ (fst a) * mi_factZ d' (snd a))%Z end.
Definition inv_idx_fact (a : J) : R := inject_Q (/ inject_Z (mi_factZ idx_dim (to_mi a))).

Lemma inv_idx_fact_eq a : inv_idx_fact a = inject_Q (/ inject_Z (Z.of_nat (idx_fact a))).
Proof.
  assert (F : forall n, factZ n = Z.of_nat (fact n)).
  { induction n as [|n IH]; [reflexivity|]. change (factZ (S n)) with (Z.of_nat (S n) * factZ n)%Z. rewrite IH, <- Nat2Z.inj_mul. reflexivity. }
  assert (G : forall d (b : multi_index d), mi_factZ d b = Z.of_nat (mi_fact d b)).
  { induction d as [|d IH]; intros b; [reflexivity|]. cbn [mi_factZ mi_fact]. rewrite F, IH, <- Nat2Z.inj_mul. reflexivity. }
  unfold inv_idx_fact, idx_fact. rewrite G. reflexivity.
Qed.

Definition germ_term (c : J -> E) (x : point) (a : J) : E :=
  (inv_idx_fact a *: act_mono idx_dim (fun i => tuple_nth i x 0) (to_mi a) (c a))%V.

Definition coords_le (x : point) (s : R) := forall i, (i < idx_dim (J := J))%nat -> `|tuple_nth i x 0| <= s.

Definition germ_block (g : germ) (x : point) (n : nat) : E :=
  vsum_list (germ_term (germ_coeffs g) x) (of_degree n).

Definition germ_partial (g : germ) (x : point) (N : nat) : E :=
  vsum_list (fun n => vsum_list (fun a =>
    (inv_idx_fact a *: act_mono idx_dim (fun i => tuple_nth i x 0) (to_mi a) (germ_coeffs g a))%V)
      (of_degree n)) (seq 0 N).

Lemma germ_bound_nonneg (g : germ (J := J) (E := E)) : (0 <= germ_bound g)%Q.
Proof. apply Qle_of; rewrite Q0; apply (germ_bounded g []), NoDup_nil. Qed.

Definition in_half_radius (g : germ (J := J) (E := E)) (x : point) :=
  coords_le x (inject_Q (germ_radius g / 2)).

Lemma germ_term_bound c rho x a N : (0 <= rho)%Q -> coords_le x (inject_Q (rho / 2)) ->
  (N <= degree a)%nat ->
  `|germ_term c x a| <= npow inv2 N * (`|c a| * inject_Q (hurwitz_weight rho a)).
Proof.
  intros Hr Hx Ha; unfold germ_term; rewrite norm_scale.
  assert (Hf : 0 <= inv_idx_fact a)
    by (rewrite inv_idx_fact_eq, <- Q0; apply Qle, Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia).
  assert (Hrho : 0 <= (inject_Q rho : R)) by (rewrite <- Q0; apply Qle, Hr).
  assert (Hhalf : inject_Q (rho / 2) == inv2 * (inject_Q rho : R)).
  { pose proof (npow_inv2 (R := CR) 1) as I; cbn [npow two_pow] in I; rewrite mul1 in I.
    rewrite I, <- archimedean.Qmult; apply injectQ_proper; unfold Qdiv; apply Qmult_comm. }
  assert (W : inject_Q (hurwitz_weight rho a) == npow (inject_Q rho) (degree a) * inv_idx_fact a).
  { unfold hurwitz_weight, Qdiv; rewrite inv_idx_fact_eq, archimedean.Qmult, npow_inject_Qpower; reflexivity. }
  assert (B : `|act_mono idx_dim (fun i => tuple_nth i x vzero) (to_mi a) (c a)|
              <= npow inv2 (degree a) * npow (inject_Q rho) (degree a) * `|c a|).
  { rewrite <- npow_mult. apply act_mono_bound; [apply mul_pos_pos; [apply inv2_pos|exact Hrho]|].
    intros i Hi; rewrite <- Hhalf; apply Hx, Hi. }
  rewrite (abs_pos _ Hf), W.
  apply (le_trans _ (inv_idx_fact a * (npow inv2 N * npow (inject_Q rho) (degree a) * `|c a|))).
  - apply mul_le_compat_pos; [exact Hf|]. apply (le_trans _ _ _ B).
    apply mul_le_le_compat_pos; [apply mul_pos_pos; apply npow_pos; [apply inv2_pos|exact Hrho]|apply norm_nonneg| |apply le_refl].
    apply mul_le_le_compat_pos; [apply npow_pos, inv2_pos|apply npow_pos, Hrho|apply npow_inv2_anti, Ha|apply le_refl].
  - setoid_replace (inv_idx_fact a * (npow inv2 N * npow (inject_Q rho) (degree a) * `|c a|))
      with (npow inv2 N * (`|c a| * (npow (inject_Q rho) (degree a) * inv_idx_fact a))) by ring.
    apply le_refl.
Qed.

Lemma germ_terms_bound c rho x L N : (0 <= rho)%Q -> coords_le x (inject_Q (rho / 2)) ->
  (forall a, In a L -> (N <= degree a)%nat) ->
  `|vsum_list (germ_term c x) L| <= npow inv2 N * weighted_sum c rho L.
Proof.
  intros Hr Hx HL; apply (le_trans _ _ _ (norm_vsum_list _ _)).
  induction L as [|a L IH]; simpl; [rewrite mul0; apply le_refl|].
  rewrite distrL; apply le_le_plus_le.
  - apply germ_term_bound; auto; apply HL; left; reflexivity.
  - apply IH; intros; apply HL; right; assumption.
Qed.

Lemma of_degrees_nodup N m : NoDup (flat_map of_degree (seq N m)).
Proof.
  apply NoDup_flat_map_disjoint; [apply seq_NoDup|intros; apply of_degree_nodup|].
  intros i j a _ _ Hi Hj; apply of_degree_spec in Hi, Hj; congruence.
Qed.

Lemma of_degrees_ge N m a : In a (flat_map of_degree (seq N m)) -> (N <= degree a)%nat.
Proof.
  rewrite in_flat_map; intros [n [Hn Ha]]; apply in_seq in Hn; apply of_degree_spec in Ha; lia.
Qed.

Lemma in_degrees_below N a : In a (flat_map of_degree (seq 0 N)) <-> (degree a < N)%nat.
Proof.
  rewrite in_flat_map. split.
  - intros [n [Hn Ha]]. apply in_seq in Hn. apply of_degree_spec in Ha. lia.
  - intros Ha. exists (degree a). split; [apply in_seq; lia|apply of_degree_spec; reflexivity].
Qed.

Lemma germ_partial_add g x N m :
  germ_partial g x (N + m)
  == (germ_partial g x N + vsum_list (germ_term (germ_coeffs g) x) (flat_map of_degree (seq N m)))%V.
Proof.
  unfold germ_partial; rewrite seq_app, vsum_list_app, vsum_list_flat_map; reflexivity.
Qed.

Section Bounds.
Variables (g : germ (J := J) (E := E)) (x : point).
Hypothesis Hx : in_half_radius g x.
Local Notation M := (inject_Q (germ_bound g)).

Lemma germ_radius_nonneg : (0 <= germ_radius g)%Q.
Proof. apply Qlt_le_weak, germ_radius_pos. Qed.

Lemma germ_partial_tail N m :
  `|germ_partial g x (N + m) - germ_partial g x N| <= npow inv2 N * M.
Proof.
  rewrite germ_partial_add, vsub_vadd_l.
  apply (le_trans _ _ _ (germ_terms_bound _ _ _ _ N germ_radius_nonneg Hx (of_degrees_ge N m))).
  apply mul_le_compat_pos; [apply npow_pos, inv_Sn_pos|apply germ_bounded, of_degrees_nodup].
Qed.

Lemma germ_partial_bound N : `|germ_partial g x N| <= M.
Proof.
  rewrite <- (vadd0_l (germ_partial g x N)), (germ_partial_add g x 0 N); simpl germ_partial.
  rewrite !vadd0_l; apply (le_trans _ _ _ (germ_terms_bound _ _ _ _ 0 germ_radius_nonneg Hx (of_degrees_ge 0 N))).
  simpl npow; rewrite mulC, mul1; apply germ_bounded, of_degrees_nodup.
Qed.

Definition germ_shift : nat := S (Z.to_nat (Qceiling (germ_bound g))).

Lemma germ_partial_fast n :
  `|germ_partial g x (germ_shift + S n) - germ_partial g x (germ_shift + n)|
  <= npow inv2 (S n).
Proof.
  replace (germ_shift + S n)%nat with (germ_shift + n + 1)%nat by lia.
  apply (le_trans _ _ _ (germ_partial_tail _ _)); unfold germ_shift.
  replace (S (Z.to_nat (Qceiling (germ_bound g))) + n)%nat
    with (Z.to_nat (Qceiling (germ_bound g)) + S n)%nat by lia.
  rewrite npow_plus.
  setoid_replace (npow inv2 (Z.to_nat (Qceiling (germ_bound g))) * npow inv2 (S n) * M)
    with (npow inv2 (S n) * (npow inv2 (Z.to_nat (Qceiling (germ_bound g))) * M)) by ring.
  rewrite <- (mul1 (npow inv2 (S n))) at 2.
  apply mul_le_compat_pos; [apply npow_pos, inv_Sn_pos|apply inv2_ceiling].
Qed.

Definition germ_eval_sig :
  { v : E | forall n, `|v - germ_partial g x (germ_shift + n)| <= npow inv2 n } :=
  limit _ germ_partial_fast.
End Bounds.

Definition time_point (t : K) : K^1 := tuple_cons t nil_tuple.

Definition germ_eval g x (Hx : in_half_radius g x) : E := proj1_sig (germ_eval_sig g x Hx).

Theorem germ_eval_spec g x Hx N :
  `|germ_eval g x Hx - germ_partial g x N| <= npow inv2 N * inject_Q (germ_bound g).
Proof.
  apply le_of_inv2; intros m.
  apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial g x (germ_shift g + (N + m))%nat) _)).
  rewrite addC; apply le_le_plus_le.
  - replace (germ_shift g + (N + m))%nat with (N + (germ_shift g + m))%nat by lia.
    apply germ_partial_tail, Hx.
  - apply (le_trans _ _ _ (proj2_sig (germ_eval_sig g x Hx) (N + m)%nat)), npow_inv2_anti; lia.
Qed.

Theorem germ_eval_bound g x Hx : `|germ_eval g x Hx| <= inject_Q (germ_bound g).
Proof.
  apply le_of_inv2; intros m.
  rewrite (vadd_vsub (germ_eval g x Hx) (germ_partial g x (germ_shift g + m))).
  apply (le_trans _ _ _ (norm_triangle _ _)); rewrite addC; apply le_le_plus_le.
  - apply germ_partial_bound, Hx.
  - apply (proj2_sig (germ_eval_sig g x Hx)).
Qed.

(** The value is Lipschitz with constant M / rho on the domain *)
Lemma act_pow_lip (x x' : K) k (y : E) (s e : R) : 0 <= s -> `|x| <= s -> `|x'| <= s -> `|x - x'| <= e ->
  s * `|act_pow x k y - act_pow x' k y| <= npow s k * (inject_Q (qnat k) * (e * `|y|)).
Proof.
  intros Hs Hx Hx' He. assert (E0 : 0 <= e) by (apply (le_trans _ _ _ (norm_nonneg (x - x')%V) He)).
  induction k as [|k IH]; simpl.
  - rewrite vsub_diag, norm_vzero. setoid_replace (inject_Q (qnat 0)) with (0 : R) by (rewrite <- Q0; apply injectQ_proper; reflexivity).
    setoid_replace (s * 0 : R) with (0 : R) by ring. setoid_replace (1 * (0 * (e * `|y|)) : R) with (0 : R) by ring. apply le_refl.
  - rewrite (vsub_split _ (act x' (act_pow x k y)) _), <- act_vsub_l, <- act_vsub_r.
    rewrite (injectQ_proper _ _ (qnat_S k)), archimedean.Qplus, Q1.
    setoid_replace (s * npow s k * ((inject_Q (qnat k) + 1) * (e * `|y|)))
      with (s * (e * (npow s k * `|y|)) + s * (npow s k * (inject_Q (qnat k) * (e * `|y|)))) by ring.
    apply (le_trans _ _ _ (mul_le_compat_pos Hs (norm_triangle _ _))). rewrite distrL. apply le_le_plus_le.
    + apply mul_le_compat_pos; [exact Hs|]. apply (le_trans _ _ _ (norm_act _ _)).
      apply mul_le_le_compat_pos; [apply norm_nonneg|apply norm_nonneg|exact He|apply act_pow_bound; assumption].
    + apply (le_trans _ (s * (`|x'| * `|act_pow x k y - act_pow x' k y|))); [apply mul_le_compat_pos; [exact Hs|apply norm_act]|].
      setoid_replace (s * (`|x'| * `|act_pow x k y - act_pow x' k y|))
        with (`|x'| * (s * `|act_pow x k y - act_pow x' k y|)) by ring.
      apply mul_le_le_compat_pos; [apply norm_nonneg|apply mul_pos_pos; [exact Hs|apply norm_nonneg]|exact Hx'|exact IH].
Qed.

Lemma act_mono_lip d (f f' : nat -> K) a (y : E) (s e : R) : 0 <= s -> 0 <= e ->
  (forall i, (i < d)%nat -> `|f i| <= s /\ `|f' i| <= s /\ `|f i - f' i| <= e) ->
  s * `|act_mono d f a y - act_mono d f' a y| <= npow s (mi_degree d a) * (inject_Q (qnat (mi_degree d a)) * (e * `|y|)).
Proof.
  revert f f'; induction d as [|d IH]; intros f f' Hs E0 Hf; simpl.
  - rewrite vsub_diag, norm_vzero. setoid_replace (inject_Q (qnat 0)) with (0 : R) by (rewrite <- Q0; apply injectQ_proper; reflexivity).
    setoid_replace (s * 0 : R) with (0 : R) by ring. setoid_replace (1 * (0 * (e * `|y|)) : R) with (0 : R) by ring. apply le_refl.
  - destruct (Hf 0%nat ltac:(lia)) as [F0 [F0' F1]].
    set (z := act_mono d (fun i => f (S i)) (snd a) y). set (z' := act_mono d (fun i => f' (S i)) (snd a) y).
    set (k := fst a). set (m := mi_degree d (snd a)).
    assert (Hz : `|z| <= npow s m * `|y|) by (apply act_mono_bound; [exact Hs|intros i Hi; apply Hf; lia]).
    rewrite (vsub_split _ (act_pow (f' 0%nat) k z) _).
    assert (Ed : (act_pow (f' 0%nat) k z - act_pow (f' 0%nat) k z' == act_pow (f' 0%nat) k (z - z'))%V).
    { rewrite (act_pow_proper _ _ _ _ (vadd_vsub z z')) at 1. rewrite act_pow_vadd, vaddC. apply vsub_vadd_l. }
    rewrite Ed, npow_plus.
    assert (Eq : (qnat (k + m) == qnat k + qnat m)%Q) by (unfold qnat; rewrite Nat2Z.inj_add, inject_Z_plus; reflexivity).
    rewrite (injectQ_proper _ _ Eq), archimedean.Qplus.
    setoid_replace (npow s k * npow s m * ((inject_Q (qnat k) + inject_Q (qnat m)) * (e * `|y|)))
      with (npow s k * (inject_Q (qnat k) * (e * (npow s m * `|y|))) + npow s k * (npow s m * (inject_Q (qnat m) * (e * `|y|)))) by ring.
    apply (le_trans _ _ _ (mul_le_compat_pos Hs (norm_triangle _ _))). rewrite distrL. apply le_le_plus_le.
    + apply (le_trans _ _ _ (act_pow_lip _ _ k z s e Hs F0 F0' F1)).
      apply mul_le_compat_pos; [apply npow_pos, Hs|]. apply mul_le_compat_pos; [apply inject_Q_nonneg, qnat_nonneg|].
      apply mul_le_compat_pos; [exact E0|exact Hz].
    + apply (le_trans _ (s * (npow s k * `|z - z'|))); [apply mul_le_compat_pos; [exact Hs|apply act_pow_bound; assumption]|].
      setoid_replace (s * (npow s k * `|z - z'|)) with (npow s k * (s * `|z - z'|)) by ring.
      apply mul_le_compat_pos; [apply npow_pos, Hs|]. apply IH; [exact Hs|exact E0|]. intros i Hi. apply Hf. lia.
Qed.

Lemma npow_inv2_mul n : inject_Q (qnat n) * npow inv2 n <= (inv2 : R).
Proof.
  destruct n as [|n].
  - setoid_replace (inject_Q (qnat 0) * npow inv2 0) with (0 : R) by (setoid_replace (inject_Q (qnat 0)) with (0 : R) by (rewrite <- Q0; apply injectQ_proper; reflexivity); ring).
    apply inv2_pos.
  - simpl npow. setoid_replace (inject_Q (qnat (S n)) * (inv2 * npow inv2 n)) with (inv2 * (inject_Q (qnat (S n)) * npow inv2 n) : R) by ring.
    apply (le_trans _ (inv2 * 1)); [|rewrite mul1; apply le_refl]. apply mul_le_compat_pos; [apply inv2_pos|].
    rewrite npow_inv2, <- archimedean.Qmult, <- Q1. apply Qle.
    pose proof (two_pow_ge n) as P. unfold QArith_base.Qle, qnat; simpl; lia.
Qed.

Lemma germ_terms_lip c rho x x' e L : (0 <= rho)%Q -> 0 <= e ->
  coords_le x (inject_Q (rho / 2)) -> coords_le x' (inject_Q (rho / 2)) -> coords_le (x - x')%V e ->
  inject_Q (rho / 2) * `|vsum_list (germ_term c x) L - vsum_list (germ_term c x') L| <= inv2 * (e * weighted_sum c rho L).
Proof.
  intros Hr E0 Hx Hx' He. set (s := inject_Q (rho / 2)).
  assert (Hs : 0 <= s) by (apply inject_Q_nonneg, Qle_shift_div_l; [reflexivity|rewrite Qmult_0_l; exact Hr]).
  induction L as [|a L IH]; simpl.
  - rewrite vsub_diag, norm_vzero. setoid_replace (inv2 * (e * 0) : R) with (0 : R) by ring. setoid_replace (s * 0 : R) with (0 : R) by ring. apply le_refl.
  - rewrite vsub_vadd. apply (le_trans _ _ _ (mul_le_compat_pos Hs (norm_triangle _ _))). rewrite !distrL.
    apply le_le_plus_le; [|exact IH]. clear IH. unfold germ_term. rewrite <- vscale_vsub, norm_scale.
    assert (Hf : 0 <= inv_idx_fact a)
      by (rewrite inv_idx_fact_eq, <- Q0; apply Qle, Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia).
    assert (Hrho : 0 <= (inject_Q rho : R)) by (rewrite <- Q0; apply Qle, Hr).
    assert (Hhalf : s == inv2 * (inject_Q rho : R)).
    { unfold s. pose proof (npow_inv2 (R := CR) 1) as I; cbn [npow two_pow] in I; rewrite mul1 in I.
      rewrite I, <- archimedean.Qmult; apply injectQ_proper; unfold Qdiv; apply Qmult_comm. }
    assert (W : inject_Q (hurwitz_weight rho a) == npow (inject_Q rho) (degree a) * inv_idx_fact a).
    { unfold hurwitz_weight, Qdiv; rewrite inv_idx_fact_eq, archimedean.Qmult, npow_inject_Qpower; reflexivity. }
    pose proof (act_mono_lip idx_dim (fun i => tuple_nth i x 0%V) (fun i => tuple_nth i x' 0%V) (to_mi a) (c a) s e Hs E0) as B.
    assert (B' := B ltac:(intros i Hi; repeat split; [apply Hx, Hi|apply Hx', Hi|specialize (He i Hi); rewrite vsub_nth in He by exact Hi; exact He])).
    clear B. change (mi_degree idx_dim (to_mi a)) with (degree a) in B'.
    rewrite (abs_pos _ Hf), W.
    set (D := `|act_mono idx_dim (fun i => tuple_nth i x 0%V) (to_mi a) (c a) - act_mono idx_dim (fun i => tuple_nth i x' 0%V) (to_mi a) (c a)|) in *.
    setoid_replace (s * (inv_idx_fact a * D)) with (inv_idx_fact a * (s * D)) by ring.
    apply (le_trans _ _ _ (mul_le_compat_pos Hf B')).
    setoid_replace (npow s (degree a)) with (npow (inv2 * (inject_Q rho : R)) (degree a)) by exact (npow_proper (degree a) _ _ Hhalf).
    rewrite npow_mult.
    set (r := npow (inject_Q rho) (degree a)).
    setoid_replace (inv_idx_fact a * (npow inv2 (degree a) * r * (inject_Q (qnat (degree a)) * (e * `|c a|))))
      with (inv_idx_fact a * r * (e * `|c a|) * (inject_Q (qnat (degree a)) * npow inv2 (degree a))) by ring.
    setoid_replace (inv2 * (e * (`|c a| * (r * inv_idx_fact a)))) with (inv_idx_fact a * r * (e * `|c a|) * inv2) by ring.
    apply mul_le_compat_pos; [|apply npow_inv2_mul].
    repeat apply mul_pos_pos; auto; [apply npow_pos, Hrho|apply norm_nonneg].
Qed.

Theorem germ_eval_lipschitz (g : germ (J := J) (E := E)) x x' Hx Hx' e : 0 <= e -> coords_le (x - x')%V e ->
  `|germ_eval g x Hx - germ_eval g x' Hx'| <= inject_Q (germ_bound g / germ_radius g) * e.
Proof.
  intros E0 He. pose proof (germ_radius_pos g) as Rp.
  assert (P : forall N, `|germ_partial g x N - germ_partial g x' N| <= inject_Q (germ_bound g / germ_radius g) * e).
  { intros N.
    assert (Ep : forall z, germ_partial g z N == vsum_list (germ_term (germ_coeffs g) z) (flat_map of_degree (seq 0 N))).
    { intros z. unfold germ_partial. rewrite vsum_list_flat_map. reflexivity. }
    rewrite !Ep.
    pose proof (germ_terms_lip (germ_coeffs g) _ x x' e (flat_map of_degree (seq 0 N)) (Qlt_le_weak _ _ Rp) E0 Hx Hx' He) as T.
    set (D := `|vsum_list _ _ - vsum_list _ _|) in *.
    assert (W : weighted_sum (germ_coeffs g) (germ_radius g) (flat_map of_degree (seq 0 N)) <= inject_Q (germ_bound g))
      by (apply germ_bounded, of_degrees_nodup).
    assert (H2 : 0 <= (inject_Q (2 / germ_radius g) : R)) by (apply inject_Q_nonneg, Qlt_le_weak, Qlt_shift_div_l; [exact Rp|lra]).
    apply (le_trans _ (inject_Q (2 / germ_radius g) * (inv2 * (e * inject_Q (germ_bound g))))).
    - apply (le_trans _ (inject_Q (2 / germ_radius g) * (inject_Q (germ_radius g / 2) * D))).
      + rewrite <- mulA, <- archimedean.Qmult.
        assert (Eq : (2 / germ_radius g * (germ_radius g / 2) == 1)%Q) by (field; intros Z; rewrite Z in Rp; discriminate).
        rewrite (injectQ_proper _ _ Eq).
        rewrite Q1, mulC, mul1. apply le_refl.
      + apply mul_le_compat_pos; [exact H2|]. apply (le_trans _ _ _ T).
        apply mul_le_compat_pos; [apply inv2_pos|]. apply mul_le_compat_pos; assumption.
    - pose proof (npow_inv2 (R := CR) 1) as I; cbn [npow two_pow] in I; rewrite mul1 in I. rewrite I.
      setoid_replace (inject_Q (2 / germ_radius g) * (inject_Q (1 # 2) * (e * inject_Q (germ_bound g))))
        with (inject_Q (2 / germ_radius g) * inject_Q (1 # 2) * inject_Q (germ_bound g) * e : R) by ring.
      rewrite <- !archimedean.Qmult.
      assert (Eq : (2 / germ_radius g * (1 # 2) * germ_bound g == germ_bound g / germ_radius g)%Q) by (field; intros Z; rewrite Z in Rp; discriminate).
      rewrite (injectQ_proper _ _ Eq).
      apply le_refl. }
  apply le_of_inv2. intros m. set (N := (germ_shift g + S m)%nat).
  apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial g x N) _)).
  pose proof (proj2_sig (germ_eval_sig g x Hx) (S m)) as A1. pose proof (proj2_sig (germ_eval_sig g x' Hx') (S m)) as A2.
  cbv beta in A1, A2.
  apply (le_trans _ (npow inv2 (S m) + (inject_Q (germ_bound g / germ_radius g) * e + npow inv2 (S m)))).
  - apply le_le_plus_le; [exact A1|]. apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial g x' N) _)).
    apply le_le_plus_le; [apply P|]. rewrite norm_vsub_sym. exact A2.
  - rewrite <- (inv2_double m). set (h := npow inv2 (S m)). set (c := inject_Q _ * e).
    setoid_replace (h + (c + h)) with (c + (h + h)) by ring. apply le_refl.
Qed.
End GermEval.

(** * Evaluation of sums and products *)
Section EvalLinear.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingL: (ComRingTheory (A := R)).
Context {J : Type} `{IndexSet J}.
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{BanachSpace (CR := CR) E} `{!NormedModule (CR := CR) K E}.
Local Notation point := (K ^ (idx_dim (J := J))).
Local Abbreviation G := (germ (J := J) (E := E)).

(* the value is determined by the partial sums *)
Lemma germ_eval_unique (g : G) x Hx v C :
  (forall N, `|v - germ_partial g x N| <= npow inv2 N * inject_Q C) -> v == germ_eval g x Hx.
Proof.
  intros Hv. apply vsub_eq, le_of_inv2. intros m.
  set (q := (C + germ_bound g)%Q). set (N := (Z.to_nat (Qceiling q) + m)%nat).
  apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial g x N) _)).
  rewrite (norm_vsub_sym (germ_partial g x N)).
  apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ (Hv N) (germ_eval_spec g x Hx N))).
  rewrite <- distrL, <- archimedean.Qplus. fold q. unfold N. rewrite npow_plus.
  setoid_replace (npow inv2 (Z.to_nat (Qceiling q)) * npow inv2 m * inject_Q q)
    with (npow inv2 m * (npow inv2 (Z.to_nat (Qceiling q)) * inject_Q q)) by ring.
  setoid_replace (0 + npow inv2 m : R) with (npow inv2 m * 1 : R) by ring.
  apply mul_le_compat_pos; [apply npow_pos, inv2_pos|apply inv2_ceiling].
Qed.

Lemma germ_eval_ext (f g : G) (x x' : point) Hf Hg : (forall a, germ_coeffs f a == germ_coeffs g a) ->
  (forall i, (i < idx_dim (J := J))%nat -> (tuple_nth i x 0 == tuple_nth i x' 0)%V) -> germ_eval f x Hf == germ_eval g x' Hg.
Proof.
  intros Ec Ex. apply (germ_eval_unique _ _ _ _ (germ_bound f)). intros N.
  setoid_replace (germ_partial g x' N) with (germ_partial f x N); [apply germ_eval_spec|].
  apply vsum_list_ext; intros n. apply vsum_list_ext; intros a. symmetry.
  apply vscale_proper; [reflexivity|]. apply act_mono_proper; [exact Ex|apply Ec].
Qed.

(* a point in the domains of two germs is in the domain of their sum and product *)
Lemma coords_le_min (x : point) r s : coords_le x (inject_Q (r / 2)) -> coords_le x (inject_Q (s / 2)) ->
  coords_le x (inject_Q (Qmin r s / 2)).
Proof.
  intros Hr Hs i Hi. destruct (Q.min_spec r s) as [[_ Em]|[_ Em]];
    rewrite (injectQ_proper _ _ (Qmult_comp _ _ Em _ _ (Qeq_refl (/ 2)))); [apply Hr, Hi|apply Hs, Hi].
Qed.

Theorem germ_eval_add (f g : G) (x : point) Hf Hg Hfg :
  (germ_eval (germ_add f g) x Hfg == germ_eval f x Hf + germ_eval g x Hg)%V.
Proof.
  symmetry. apply (germ_eval_unique _ _ _ _ (germ_bound f + germ_bound g)). intros N.
  assert (Ep : (germ_partial (germ_add f g) x N == germ_partial f x N + germ_partial g x N)%V).
  { unfold germ_partial. rewrite <- !vsum_list_flat_map.
    induction (flat_map of_degree (seq 0 N)) as [|a L IH]; simpl; [symmetry; apply vadd0|].
    rewrite IH, act_mono_add, vscale_addr, !vaddA. apply vadd_proper; [reflexivity|].
    rewrite <- !vaddA. apply vadd_proper; [apply vaddC|reflexivity]. }
  rewrite Ep, vsub_vadd, archimedean.Qplus, distrL.
  apply (le_trans _ _ _ (norm_triangle _ _)), le_le_plus_le; apply germ_eval_spec.
Qed.
End EvalLinear.

(** * Analytic functions *)
Section Analytic.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
Context {J : Type} `{IndexSet J}.
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{BanachSpace (CR := CR) E} `{!NormedModule (CR := CR) K E}.
Local Notation point := (K ^ (idx_dim (J := J))).

Definition analytic_on (D : point -> Prop) (f : point -> E) : Type :=
  forall c, D c -> { g : germ (J := J) (E := E) |
    forall x (Hx : in_half_radius g (x - c)%V), D x -> f x == germ_eval g (x - c)%V Hx }.
End Analytic.

Section EvalProduct.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingP: (ComRingTheory (A := R)).
Context {J : Type} `{IndexSet J}.
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.
Add Ring ERingP : (ComSemiRingTheory (A := E)).
Local Notation point := (K ^ (idx_dim (J := J))).
Local Abbreviation G := (germ (J := J) (E := E)).

Lemma vsum_list_lsum {X} (h : X -> E) l : vsum_list h l == lsum h l.
Proof. induction l as [|x l IH]; simpl; [symmetry; apply alg_zero|]. rewrite alg_add, IH. reflexivity. Qed.

Lemma act_mono_mul d (f : nat -> K) (a b : multi_index d) (y z : E) :
  act_mono d f (mi_add d a b) (y * z) == act_mono d f a y * act_mono d f b z.
Proof.
  revert f; induction d as [|d IH]; intros f; simpl; [reflexivity|].
  destruct a as [n a], b as [m b]; simpl. rewrite (act_pow_proper _ _ _ _ (IH a b _)). apply act_pow_mul2.
Qed.

Lemma germ_term_mul (f g : J -> E) (x : point) a :
  germ_term (hurwitz_mul f g) x a
  == lsum (fun p => germ_term f x (fst p) * germ_term g x (snd p)) (map fst (splits a)).
Proof.
  unfold germ_term at 1. rewrite (act_mono_proper _ _ _ _ _ _ (fun _ _ => reflexivity _) (hurwitz_mul_bilinear f g a)).
  unfold bilinear_product. pose proof (splits_fact a) as Fa. pose proof (splits_add a) as Aa. revert Fa Aa.
  induction (splits a) as [|[[b c] k] l IH]; intros Fa Aa; simpl.
  - rewrite act_mono_vzero, alg_zero. apply vscale_vzero.
  - rewrite act_mono_add, vscale_addr, alg_add, IH by (intros; (eapply Fa || eapply Aa); right; eassumption).
    apply vadd_proper; [|reflexivity]. unfold split_term, germ_term; simpl.
    specialize (Fa b c k (or_introl eq_refl)). rewrite <- (Aa b c k (or_introl eq_refl)) at 2. rewrite to_mi_add.
    rewrite act_mono_scale, act_mono_mul, alg_scale_mul, mul_vscale_r, <- !vscale_mul.
    apply vscale_proper; [|reflexivity]. rewrite !inv_idx_fact_eq, <- !archimedean.Qmult. apply injectQ_proper.
    pose proof (idx_fact_pos b); pose proof (idx_fact_pos c). rewrite <- Fa, !Nat2Z.inj_mul, !inject_Z_mult.
    assert (k <> 0%nat) by (intros ->; pose proof (idx_fact_pos a); lia).
    match goal with |- ?u == ?v => change (Qeq u v) end. field. repeat split; unfold Qeq; simpl; lia.
Qed.

Lemma germ_partial_mul (f g : G) (x : point) : in_half_radius f x -> in_half_radius g x -> forall N,
  `|germ_partial f x N * germ_partial g x N - germ_partial (germ_mul f g) x N|
  <= npow inv2 N * inject_Q (germ_bound f * germ_bound g).
Proof.
  intros Hf Hg N. set (L := flat_map (of_degree (J := J)) (seq 0 N)).
  set (h := fun p : J * J => germ_term (germ_coeffs f) x (fst p) * germ_term (germ_coeffs g) x (snd p)).
  set (low := fun p : J * J => Nat.ltb (degree (fst p) + degree (snd p)) N).
  pose proof (in_degrees_below (J := J) N) as HL. fold L in HL.
  assert (Ep : forall u : G, germ_partial u x N == lsum (germ_term (germ_coeffs u) x) L)
    by (intros u; rewrite <- vsum_list_lsum; unfold L; rewrite vsum_list_flat_map; reflexivity).
  assert (Efg : germ_partial (germ_mul f g) x N == lsum h (filter low (list_prod L L))).
  { rewrite Ep, (lsum_ext _ _ L (fun a _ => germ_term_mul (germ_coeffs f) (germ_coeffs g) x a)), <- lsum_flat_map.
    apply lsum_perm, NoDup_Permutation.
    - apply splits_pairs_nodup, of_degrees_nodup.
    - apply NoDup_filter, NoDup_list_prod; apply of_degrees_nodup.
    - intros [b c]. rewrite filter_In, in_prod_iff, in_flat_map, !HL. unfold low. simpl. rewrite Nat.ltb_lt. split.
      + intros [a [Ha Hp]]. apply HL in Ha. apply in_map_iff in Hp as [[[b' c'] k] [Eb Hp]].
        simpl in Eb. injection Eb; intros; subst. apply splits_degree in Hp. lia.
      + intros [_ Hd]. destruct (splits_complete b c) as [k Hk]. exists (idx_add b c). split.
        * apply HL. rewrite <- (splits_degree _ _ _ _ Hk). exact Hd.
        * apply in_map_iff. exists (b, c, k). auto. }
  rewrite Efg, !Ep, <- lsum_list_prod. fold h. rewrite (lsum_filter h low), alg_add, vsub_vadd_l, <- vsum_list_lsum.
  apply (le_trans _ _ _ (norm_vsum_list _ _)).
  set (w := fun p : J * J => weight_term (germ_radius f) (germ_coeffs f) (fst p) * weight_term (germ_radius g) (germ_coeffs g) (snd p)).
  assert (W : forall u : G, forall a, 0 <= weight_term (germ_radius u) (germ_coeffs u) a)
    by (intros; apply weight_term_nonneg, germ_radius_nonneg).
  apply (le_trans _ (lsum (fun p => npow inv2 N * w p) (filter (fun p => negb (low p)) (list_prod L L)))).
  - apply (lsum_le (fun p => `|h p|)). intros [b c] Hp. apply filter_In in Hp as [_ Hp].
    unfold low in Hp. simpl in Hp. apply Bool.negb_true_iff, Nat.ltb_ge in Hp.
    apply (le_trans _ _ _ (norm_mul _ _)). unfold w; simpl.
    apply (le_trans _ ((npow inv2 (degree b) * weight_term (germ_radius f) (germ_coeffs f) b)
                       * (npow inv2 (degree c) * weight_term (germ_radius g) (germ_coeffs g) c))).
    + apply mul_le_le_compat_pos; try apply norm_nonneg; apply germ_term_bound; auto; apply germ_radius_nonneg.
    + setoid_replace ((npow inv2 (degree b) * weight_term (germ_radius f) (germ_coeffs f) b)
                       * (npow inv2 (degree c) * weight_term (germ_radius g) (germ_coeffs g) c))
        with (weight_term (germ_radius f) (germ_coeffs f) b * weight_term (germ_radius g) (germ_coeffs g) c * npow inv2 (degree b + degree c))
        by (rewrite npow_plus; ring).
      rewrite (mulC (npow inv2 N)). apply mul_le_compat_pos; [apply mul_pos_pos; apply W|apply npow_inv2_anti, Hp].
  - rewrite <- lsum_mul_l. apply mul_le_compat_pos; [apply npow_pos, inv2_pos|].
    apply (le_trans _ (lsum w (list_prod L L))).
    + rewrite (lsum_filter w low (list_prod L L)), addC. rewrite <- (add0 (lsum w (filter _ _))) at 1.
      apply le_le_plus_le; [apply le_refl|apply lsum_nonneg; intros; apply mul_pos_pos; apply W].
    + unfold w. rewrite lsum_list_prod, archimedean.Qmult.
      apply mul_le_le_compat_pos; try (apply lsum_nonneg; apply W); apply germ_bounded, of_degrees_nodup.
Qed.

Theorem germ_eval_mul (f g : G) (x : point) Hf Hg Hfg :
  germ_eval (germ_mul f g) x Hfg == mul (germ_eval f x Hf) (germ_eval g x Hg).
Proof.
  symmetry. apply (germ_eval_unique _ _ _ _ (germ_bound f * germ_bound g + germ_bound f * germ_bound g + germ_bound f * germ_bound g)). intros N.
  apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial f x N * germ_partial g x N) _)).
  assert (B1 : `|germ_eval f x Hf * germ_eval g x Hg - germ_partial f x N * germ_partial g x N|
               <= npow inv2 N * (inject_Q (germ_bound f) * inject_Q (germ_bound g))
                  + npow inv2 N * (inject_Q (germ_bound f) * inject_Q (germ_bound g))).
  { apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_eval f x Hf * germ_partial g x N) _)).
    rewrite <- mul_vsub_r, (mulC _ (germ_partial g x N)), (mulC (germ_partial f x N)), <- mul_vsub_r.
    apply le_le_plus_le; apply (le_trans _ _ _ (norm_mul _ _)).
    - apply (le_trans _ (inject_Q (germ_bound f) * (npow inv2 N * inject_Q (germ_bound g)))).
      + apply mul_le_le_compat_pos; try apply norm_nonneg; [apply germ_eval_bound|apply germ_eval_spec].
      + match goal with |- ?a <= ?b => setoid_replace a with b by ring end; apply le_refl.
    - apply (le_trans _ (inject_Q (germ_bound g) * (npow inv2 N * inject_Q (germ_bound f)))).
      + apply mul_le_le_compat_pos; try apply norm_nonneg; [apply germ_partial_bound, Hg|apply germ_eval_spec].
      + match goal with |- ?a <= ?b => setoid_replace a with b by ring end; apply le_refl. }
  apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ B1 (germ_partial_mul f g x Hf Hg N))).
  rewrite !archimedean.Qplus, archimedean.Qmult.
  match goal with |- ?a <= ?b => setoid_replace a with b by ring end; apply le_refl.
Qed.
End EvalProduct.

Section OneVariable.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma inv_idx_fact_nat n : inv_idx_fact n == (inject_Q (1 # Pos.of_nat (fact n)) : R).
Proof.
  rewrite inv_idx_fact_eq, nat_fact; apply injectQ_proper.
  rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0; rewrite positive_nat_Z.
  reflexivity.
Qed.

Context {E : Type} `{BanachSpace (CR := CR) E}.

Lemma in_half_radius_time {K : Type} `{NormedAlgebra (CR := CR) K} `{!NormedModule K E}
  (g : germ (J := nat) (E := E)) (t : K) :
  `|t| <= inject_Q (germ_radius g / 2) -> in_half_radius g (time_point t).
Proof.
  intros Ht [|i] Hi; [|cbn in Hi; lia]. unfold time_point. cbn [idx_dim nat_IndexSet].
  rewrite tuple_nth_cons_hd. exact Ht.
Qed.

End OneVariable.
