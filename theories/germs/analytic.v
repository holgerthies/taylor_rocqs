(*
   A germ is analytic on its domain of evaluation

   A germ f with radius rho and bound M is expanded again around a point c with
   |c_i| <= rho / 2. The coefficient at a is the value of the sum of f_(a+b) c^b / b! over
   all b, and the new series is a germ with radius rho / 4 and bound M.

   Main results:
     double_sum_bound : the bound for the sums of |f_(a+b)| (rho/4)^|a| (rho/2)^|b| / (a! b!)
     germ_analytic : a germ is analytic on the set of x with |x_i| <= rho / 2
*)
From Stdlib Require Import Qminmax Qround Qpower ZArith QArith Psatz List Arith Permutation.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz.
Require Import normedspace odesolution germ germeval polygerm germcomp.
Import ListNotations.

Section Expansion.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {J : Type} `{J_idx : IndexSet J}.
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{E_ban : BanachSpace (CR := CR) E} `{K_act : !NormedModule (CR := CR) K E}.
Local Notation point := (K ^ (idx_dim (J := J))).
Local Notation w r a := (inject_Q (hurwitz_weight r a) : R).
Local Notation below N := (flat_map of_degree (seq 0 N) : list J).

Lemma inv_idx_fact_split (n b c : J) k : In (b, c, k) (splits n) ->
  inv_idx_fact n * ntimes k 1 == (inv_idx_fact b * inv_idx_fact c : R).
Proof.
  intros Hin. pose proof (hurwitz_weight_split 1 n b c k Hin) as E1. unfold hurwitz_weight, Qdiv in E1.
  rewrite !Qpower_1, !Qmult_1_l in E1. rewrite !inv_idx_fact_eq.
  rewrite ntimes_inject, <- !archimedean.Qmult. apply injectQ_proper. unfold SetoidClass.equiv; simpl. rewrite <- E1. ring.
Qed.

Lemma weight_inv r (a : J) : w r a == inv_idx_fact a * npow (inject_Q r) (degree a).
Proof. unfold hurwitz_weight, Qdiv. rewrite inv_idx_fact_eq, archimedean.Qmult, npow_inject_Qpower. ring. Qed.

Lemma weight_add r1 r2 (n : J) : lsum (fun p => w r1 (fst p) * w r2 (snd p)) (map fst (splits n)) == w (r1 + r2) n.
Proof.
  rewrite weight_inv. unfold degree at 1. rewrite <- monomial_value_const.
  rewrite (monomial_value_ext _ _ (fun _ => inject_Q r1 + inject_Q r2)) by (intros; apply archimedean.Qplus).
  rewrite (monomial_value_add _ (fun _ => inject_Q r1) (fun _ => inject_Q r2)).
  rewrite <- (wsum_ext (mi_splits idx_dim (to_mi n)) (fun b c => npow (inject_Q r1) (degree (of_mi b)) * npow (inject_Q r2) (degree (of_mi c))))
    by (intros b c; unfold degree; rewrite !to_of_mi, !monomial_value_const; reflexivity).
  rewrite <- (wsum_splits n (fun b c => npow (inject_Q r1) (degree b) * npow (inject_Q r2) (degree c) : R)).
  assert (I : forall t, In t (splits n) -> In t (splits n)) by auto. revert I.
  generalize (splits n) at 1 3 4 as l. induction l as [|[[b c] k] l IH]; intros I; [cbn; ring|].
  cbn [map fst snd lsum fold_right wsum]. fold (lsum (fun p : J * J => w r1 (fst p) * w r2 (snd p)) (map fst l)).
  rewrite IH by (intros; apply I; right; assumption).
  rewrite distrL. apply ring_eq_plus_eq; [|reflexivity].
  rewrite !weight_inv, ntimes_spec, embNatQ, <- ntimes_inject.
  setoid_replace (inv_idx_fact b * npow (inject_Q r1) (degree b) * (inv_idx_fact c * npow (inject_Q r2) (degree c)))
    with (inv_idx_fact b * inv_idx_fact c * (npow (inject_Q r1) (degree b) * npow (inject_Q r2) (degree c)) : R) by ring.
  rewrite <- (inv_idx_fact_split n b c k (I _ (or_introl eq_refl))). ring.
Qed.

(** * The double sum *)
Variables (f : germ (J := J) (E := E)).
Local Notation rho := (germ_radius f).
Local Notation M := (inject_Q (germ_bound f) : R).
Local Notation q N := (inject_Q (qpow (Qmake 3 4) N) : R).

Lemma weight_three_quarters (n : J) : w (rho / 4 + rho / 2) n == q (degree n) * w rho n.
Proof.
  rewrite <- archimedean.Qmult. apply injectQ_proper. unfold SetoidClass.equiv; simpl. unfold hurwitz_weight, Qdiv. rewrite !Qpower_qpow.
  rewrite (qpow_eq _ ((Qmake 3 4) * rho)%Q) by field. rewrite qpow_mul. ring.
Qed.

Lemma q_anti n m : (n <= m)%nat -> q m <= q n.
Proof.
  intros L. apply archimedean.Qle. replace m with (n + (m - n))%nat by lia. rewrite qpow_add.
  pose proof (qpow_nonneg (Qmake 3 4) n ltac:(discriminate)). pose proof (qpow_nonneg (Qmake 3 4) (m - n) ltac:(discriminate)).
  pose proof (qpow_le1 (Qmake 3 4) (m - n) ltac:(discriminate) ltac:(discriminate)). nra.
Qed.

Lemma q_three m : q (3 * m) <= npow inv2 m.
Proof.
  rewrite npow_inv2_qhalf. apply archimedean.Qle. rewrite qhalf_qpow. induction m as [|m IH]; [discriminate|].
  replace (3 * S m)%nat with (S (S (S (3 * m)))) by lia. cbn [qpow]. pose proof (qpow_nonneg (Qmake 3 4) (3 * m) ltac:(discriminate)). lra.
Qed.

Lemma double_sum_bound (L : list J) (B : J -> list J) N : NoDup L -> (forall a, In a L -> NoDup (B a)) ->
  (forall a b, In a L -> In b (B a) -> (N <= degree a + degree b)%nat) ->
  lsum (fun a => w (rho / 4) a * lsum (fun b => `|germ_coeffs f (idx_add a b)| * w (rho / 2) b) (B a)) L <= q N * M.
Proof.
  intros HL HB HN. pose proof (Qlt_le_weak _ _ (germ_radius_pos f)) as R0.
  assert (W : forall r (a : J), (0 <= r)%Q -> 0 <= w r a) by (intros; apply inject_Q_nonneg, hurwitz_weight_nonneg; assumption).
  assert (R4 : (0 <= rho / 4)%Q) by (apply Qle_shift_div_l; [reflexivity|lra]).
  assert (R2 : (0 <= rho / 2)%Q) by (apply Qle_shift_div_l; [reflexivity|lra]).
  set (phi := fun p : J * J => `|germ_coeffs f (idx_add (fst p) (snd p))| * (w (rho / 4) (fst p) * w (rho / 2) (snd p))).
  set (P := flat_map (fun a => map (pair a) (B a)) L).
  setoid_replace (lsum (fun a => w (rho / 4) a * lsum (fun b => `|germ_coeffs f (idx_add a b)| * w (rho / 2) b) (B a)) L) with (lsum phi P).
  2:{ unfold P. rewrite lsum_flat_map. apply lsum_ext. intros a _. rewrite lsum_map, lsum_mul_l. apply lsum_ext. intros b _. unfold phi. cbn [fst snd]. ring. }
  set (S := nodup idx_eq_dec (map (fun p => idx_add (fst p) (snd p)) P)).
  assert (NP : NoDup P).
  { apply NoDup_flat_map_disjoint; [exact HL| |].
    - intros a Ha. apply NoDup_map_NoDup_ForallPairs; [|apply HB, Ha]. intros x y _ _ Exy. injection Exy; auto.
    - intros a a' p _ _ I1 I2. apply in_map_iff in I1 as [? [<- _]], I2 as [? [I2 _]]. injection I2; auto. }
  apply (le_trans _ (lsum phi (flat_map (fun n => map fst (splits n)) S))).
  { apply (lsum_incl (pair_eq_dec idx_eq_dec idx_eq_dec) phi (fun p => mul_pos_pos _ _ (norm_nonneg _) (mul_pos_pos _ _ (W _ _ R4) (W _ _ R2)))); [exact NP|].
    intros [a b] I. apply in_flat_map. exists (idx_add a b). split.
    - apply nodup_In, in_map_iff. exists (a, b). auto.
    - destruct (splits_complete a b) as [k Hk]. apply in_map_iff. exists (a, b, k). auto. }
  rewrite lsum_flat_map. apply (le_trans _ (lsum (fun n => q N * (`|germ_coeffs f n| * w rho n)) S)).
  - apply lsum_le. intros n Hn.
    setoid_replace (lsum phi (map fst (splits n))) with (`|germ_coeffs f n| * w (rho / 4 + rho / 2) n).
    2:{ rewrite <- weight_add, lsum_mul_l. apply lsum_ext. intros [a b] I. apply in_map_iff in I as [[[a' b'] k] [Eab I]]. cbn in Eab. injection Eab; intros; subst.
        unfold phi. cbn [fst snd]. rewrite (splits_add _ _ _ _ I). reflexivity. }
    rewrite weight_three_quarters.
    setoid_replace (`|germ_coeffs f n| * (q (degree n) * w rho n)) with (`|germ_coeffs f n| * w rho n * q (degree n)) by ring.
    rewrite (mulC (q N)). apply mul_le_compat_pos; [apply mul_pos_pos; [apply norm_nonneg|apply W, R0]|]. apply q_anti.
    apply nodup_In, in_map_iff in Hn as [[a b] [<- I]]. apply in_flat_map in I as [a' [Ha I]]. apply in_map_iff in I as [b' [Eb Hb]].
    injection Eb; intros; subst. cbn [fst snd]. destruct (splits_complete a b) as [k Hk]. rewrite <- (splits_degree _ _ _ _ Hk). apply HN; assumption.
  - rewrite <- lsum_mul_l. apply mul_le_compat_pos; [apply inject_Q_nonneg, qpow_nonneg; discriminate|].
    apply (germ_bounded f S), NoDup_nodup.
Qed.

(** * The coefficients at c *)
Variables (c : point) (Hc : coords_le c (inject_Q (rho / 2))).
Local Notation W a := (w (rho / 4) a).
Local Notation S a m := (vsum_list (germ_term (fun b => germ_coeffs f (idx_add a b)) c) (below m)).

Lemma rho4_pos : (0 < rho / 4)%Q.
Proof. pose proof (germ_radius_pos f). apply Qlt_shift_div_l; [reflexivity|lra]. Qed.

Lemma weight_nonneg r (a : J) : (0 <= r)%Q -> 0 <= w r a.
Proof. intros Hr. apply inject_Q_nonneg, hurwitz_weight_nonneg, Hr. Qed.

Lemma hurwitz_weight_pos r (a : J) : (0 < r)%Q -> (0 < hurwitz_weight r a)%Q.
Proof.
  intros Hr. unfold hurwitz_weight. rewrite Qpower_qpow. apply Qlt_shift_div_l; [|rewrite Qmult_0_l; apply qpow_pos, Hr].
  pose proof (idx_fact_pos a). unfold Qlt. simpl. lia.
Qed.

Lemma norm_germ_term (g : J -> E) (x : point) s b : (0 <= s)%Q -> coords_le x (inject_Q s) -> `|germ_term g x b| <= `|g b| * w s b.
Proof.
  intros Hs Hx. unfold germ_term. assert (I0 : 0 <= (inv_idx_fact b : R)) by (rewrite inv_idx_fact_eq; apply inject_Q_nonneg, Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia).
  rewrite norm_scale, (abs_pos _ I0), weight_inv.
  setoid_replace (`|g b| * (inv_idx_fact b * npow (inject_Q s) (degree b))) with (inv_idx_fact b * (npow (inject_Q s) (degree b) * `|g b|)) by ring.
  apply mul_le_compat_pos; [exact I0|]. apply act_mono_bound; [apply inject_Q_nonneg, Hs|exact Hx].
Qed.

Lemma norm_germ_terms (g : J -> E) (x : point) s l : (0 <= s)%Q -> coords_le x (inject_Q s) ->
  `|vsum_list (germ_term g x) l| <= lsum (fun b => `|g b| * w s b) l.
Proof. intros Hs Hx. apply (le_trans _ _ _ (norm_vsum_list _ _)). apply lsum_le. intros b _. apply norm_germ_term; assumption. Qed.

Lemma partial_tails (L : list J) (s k : J -> nat) N : NoDup L -> (forall a, In a L -> (N <= degree a + s a)%nat) ->
  lsum (fun a => W a * `|S a (s a + k a) - S a (s a)|) L <= q N * M.
Proof.
  intros HL HN. pose proof (Qlt_le_weak _ _ (germ_radius_pos f)) as R0.
  refine (le_trans _ _ _ _ (double_sum_bound L (fun a => flat_map of_degree (seq (s a) (k a))) N HL _ _)).
  - apply lsum_le. intros a _. apply mul_le_compat_pos; [apply weight_nonneg, Qlt_le_weak, rho4_pos|].
    rewrite seq_app, flat_map_app, vsum_list_app, vsub_vadd_l.
    apply norm_germ_terms; [apply Qle_shift_div_l; [reflexivity|lra]|exact Hc].
  - intros. apply of_degrees_nodup.
  - intros a b Ha Hb. apply of_degrees_ge in Hb. specialize (HN a Ha). lia.
Qed.

Definition coeff_bound (a : J) : Q := (germ_bound f / hurwitz_weight (rho / 4) a)%Q.

Lemma coeff_bound_weight a : W a * inject_Q (coeff_bound a) == M.
Proof.
  rewrite <- archimedean.Qmult. apply injectQ_proper. unfold coeff_bound, SetoidClass.equiv; simpl. field.
  pose proof (hurwitz_weight_pos _ a rho4_pos). intros C. rewrite C in H. discriminate.
Qed.

Lemma partial_tail a m k : `|S a (3 * m + k) - S a (3 * m)| <= npow inv2 m * inject_Q (coeff_bound a).
Proof.
  pose proof (partial_tails [a] (fun _ => (3 * m)%nat) (fun _ => k) (3 * m) ltac:(repeat constructor; auto) ltac:(intros; cbv beta; lia)) as T.
  cbn [lsum fold_right] in T. rewrite add0 in T.
  apply (le_div _ _ (W a) (hurwitz_weight (rho / 4) a)); [apply hurwitz_weight_pos, rho4_pos|apply le_refl|].
  rewrite mulC. apply (le_trans _ _ _ T).
  setoid_replace (npow inv2 m * inject_Q (coeff_bound a) * W a) with (npow inv2 m * (W a * inject_Q (coeff_bound a))) by ring.
  rewrite coeff_bound_weight, (mulC _ M), (mulC _ M). apply mul_le_compat_pos; [apply inject_Q_nonneg, germ_bound_nonneg|apply q_three].
Qed.

Definition coeff_shift (a : J) : nat := Z.to_nat (Qceiling (coeff_bound a)).

Lemma partial_fast a n : `|S a (3 * (coeff_shift a + Datatypes.S n)) - S a (3 * (coeff_shift a + n))| <= npow inv2 n.
Proof.
  replace (3 * (coeff_shift a + Datatypes.S n))%nat with (3 * (coeff_shift a + n) + 3)%nat by lia.
  apply (le_trans _ _ _ (partial_tail _ _ _)). rewrite npow_plus.
  setoid_replace (npow inv2 (coeff_shift a) * npow inv2 n * inject_Q (coeff_bound a))
    with (npow inv2 n * (npow inv2 (coeff_shift a) * inject_Q (coeff_bound a))) by ring.
  rewrite <- (mul1 (npow inv2 n)) at 2. apply mul_le_compat_pos; [apply npow_pos, inv2_pos|apply inv2_ceiling].
Qed.

(* the coefficient at a of the expansion around c *)
Definition expansion_sig a : { v : E | forall n, `|v - S a (3 * (coeff_shift a + Datatypes.S n))| <= npow inv2 n } :=
  limit (fun n => S a (3 * (coeff_shift a + Datatypes.S n))) (fun n => partial_fast a (Datatypes.S n)).
Definition expansion_coeffs a : E := proj1_sig (expansion_sig a).

Lemma expansion_coeffs_spec a m : W a * `|expansion_coeffs a - S a (3 * m)| <= npow inv2 m * M.
Proof.
  apply (le_trans _ (W a * (npow inv2 m * inject_Q (coeff_bound a)))).
  - apply mul_le_compat_pos; [apply weight_nonneg, Qlt_le_weak, rho4_pos|]. apply le_of_inv2. intros j.
    apply (le_trans _ _ _ (norm_vsub_triangle _ (S a (3 * (coeff_shift a + Datatypes.S (m + j)))) _)). rewrite addC. apply le_le_plus_le.
    + replace (3 * (coeff_shift a + Datatypes.S (m + j)))%nat with (3 * m + 3 * (coeff_shift a + Datatypes.S j))%nat by lia. apply partial_tail.
    + apply (le_trans _ _ _ (proj2_sig (expansion_sig a) (m + j)%nat)), npow_inv2_anti. lia.
  - setoid_replace (W a * (npow inv2 m * inject_Q (coeff_bound a))) with (npow inv2 m * (W a * inject_Q (coeff_bound a))) by ring.
    rewrite coeff_bound_weight. apply le_refl.
Qed.

Lemma le_of_inv2_mul (u v : R) C : (0 <= C)%Q -> (forall m, u <= v + npow inv2 m * inject_Q C) -> u <= v.
Proof.
  intros C0 Hu. apply le_closed. intros eps He. destruct (inv2_small (CR := CR) C eps C0 He) as [N HN].
  apply (le_trans _ _ _ (Hu N)). apply le_le_plus_le; [apply le_refl|apply HN; lia].
Qed.

Lemma expansion_l1 : l1_bounded expansion_coeffs (rho / 4) (germ_bound f).
Proof.
  intros L HL. rewrite weighted_sum_terms. pose proof (germ_bound_nonneg f) as M0.
  apply (le_of_inv2_mul _ _ (qnat (length L) * germ_bound f) (Qmult_le_0_compat _ _ (qnat_nonneg _) M0)). intros m.
  apply (le_trans _ (lsum (fun a => W a * `|S a (0 + 3 * m) - S a 0| + npow inv2 m * M) L)).
  - apply lsum_le. intros a _. unfold weight_term. rewrite mulC.
    apply (le_trans _ (W a * (`|S a (0 + 3 * m) - S a 0| + `|expansion_coeffs a - S a (3 * m)|))).
    + apply mul_le_compat_pos; [apply weight_nonneg, Qlt_le_weak, rho4_pos|].
      rewrite addC. cbn [Nat.add seq flat_map vsum_list fold_right]. rewrite vsub_vzero.
      rewrite (vadd_vsub (expansion_coeffs a) (S a (3 * m))) at 1. apply norm_triangle.
    + rewrite distrL. apply le_le_plus_le; [apply le_refl|apply expansion_coeffs_spec].
  - rewrite lsum_add, lsum_const, archimedean.Qmult. apply le_le_plus_le.
    + apply (le_trans _ _ _ (partial_tails L (fun _ => 0%nat) (fun _ => (3 * m)%nat) 0 HL ltac:(intros; cbv beta; lia))).
      setoid_replace (q 0) with (1 : R) by (rewrite <- Q1; apply injectQ_proper; reflexivity). rewrite mulC, mul1. apply le_refl.
    + setoid_replace (inject_Q (qnat (length L)) * (npow inv2 m * M)) with (npow inv2 m * (inject_Q (qnat (length L)) * M)) by ring. apply le_refl.
Qed.

Definition germ_expansion : germ (J := J) (E := E) :=
  {| germ_coeffs := expansion_coeffs; germ_radius := rho / 4; germ_bound := germ_bound f; germ_radius_pos := rho4_pos; germ_l1 := expansion_l1 |}.

(** * The value of the expansion *)
Lemma norm_vsum_list_vsub {X} (G G' : X -> E) l : `|vsum_list G l - vsum_list G' l| <= lsum (fun x => `|G x - G' x|) l.
Proof.
  induction l as [|y l IH]; cbn [vsum_list lsum fold_right]; [rewrite vsub_diag, norm_vzero; apply le_refl|].
  rewrite vsub_vadd. apply (le_trans _ _ _ (norm_triangle _ _)), le_le_plus_le; [apply le_refl|exact IH].
Qed.

Lemma act_mono_monomial e (g : nat -> K) a (y : E) : act_mono e g a y == act (monomial_value e g a) y.
Proof.
  assert (P : forall k n (z : E), act_pow k n z == act (npow k n) z).
  { intros k n z. induction n as [|n IHn]; cbn [act_pow npow]; [symmetry; apply act_one|]. rewrite act_mul, IHn. reflexivity. }
  revert g y; induction e as [|e IH]; intros g y; cbn [act_mono monomial_value]; [symmetry; apply act_one|].
  rewrite P, IH, act_mul. reflexivity.
Qed.

Local Notation crd x := (fun i => tuple_nth i x 0%V).

(* the terms of the double sum with indices a, b *)
Local Notation dterm h g := (fun p : J * J =>
  (inv_idx_fact (fst p) *: act_mono idx_dim (crd h) (to_mi (fst p)) (germ_term (fun b => g (idx_add (fst p) b)) c (snd p)))%V).

Lemma germ_term_split (g : J -> E) (x h : point) n : (forall i, (i < idx_dim (J := J))%nat -> crd x i == crd h i + crd c i) ->
  germ_term g x n == vsum_list (dterm h g) (map fst (splits n)).
Proof.
  intros Hxh. unfold germ_term at 1. rewrite act_mono_monomial, (monomial_value_ext _ _ _ _ Hxh), monomial_value_add.
  rewrite <- (wsum_ext (mi_splits idx_dim (to_mi n)) (fun b c' => monomial_value _ (crd h) (to_mi (of_mi b)) * monomial_value _ (crd c) (to_mi (of_mi c'))))
    by (intros; rewrite !to_of_mi; reflexivity).
  rewrite <- (wsum_splits n (fun b c' => monomial_value _ (crd h) (to_mi b) * monomial_value _ (crd c) (to_mi c'))).
  assert (I : forall t, In t (splits n) -> In t (splits n)) by auto. revert I.
  generalize (splits n) at 1 3 4 as l. induction l as [|[[b b'] k] l IH]; intros I; cbn [map fst snd wsum vsum_list fold_right].
  - rewrite act_zero. apply vscale_vzero.
  - pose proof (I _ (or_introl eq_refl)) as Ib. rewrite alg_add, act_vadd_l, vscale_addr. apply vadd_proper; [|apply IH; intros; apply I; right; assumption].
    unfold germ_term. rewrite (splits_add _ _ _ _ Ib), act_mono_scale, <- vscale_mul, <- (inv_idx_fact_split n b b' k Ib), !act_mono_monomial.
    rewrite ntimes_vscale, act_vscale_l, act_mul, vscale_mul. reflexivity.
Qed.

Lemma germ_partial_terms (g : germ (J := J) (E := E)) x N : germ_partial g x N == vsum_list (germ_term (germ_coeffs g) x) (below N).
Proof. unfold germ_partial. rewrite vsum_list_flat_map. reflexivity. Qed.

Lemma double_sum_perm N : Permutation (flat_map (fun n => map fst (splits n)) (below N))
  (flat_map (fun a => map (pair a) (below (N - degree a))) (below N)).
Proof.
  apply NoDup_Permutation; [apply splits_pairs_nodup, of_degrees_nodup| |].
  - apply NoDup_flat_map_disjoint; [apply of_degrees_nodup| |].
    + intros a _. apply NoDup_map_NoDup_ForallPairs; [|apply of_degrees_nodup]. intros x y _ _ Exy. injection Exy; auto.
    + intros a a' p _ _ I1 I2. apply in_map_iff in I1 as [? [<- _]], I2 as [? [I2 _]]. injection I2; auto.
  - intros [a b]. rewrite !in_flat_map. split.
    + intros [n [Hn I]]. apply in_map_iff in I as [[[a' b'] k] [Eab I]]. cbn in Eab. injection Eab; intros; subst.
      apply in_degrees_below in Hn. pose proof (splits_degree _ _ _ _ I). exists a. split; [apply in_degrees_below; lia|].
      apply in_map, in_degrees_below. lia.
    + intros [a' [Ha I]]. apply in_map_iff in I as [b' [Eab Hb]]. injection Eab; intros; subst. apply in_degrees_below in Ha, Hb.
      destruct (splits_complete a b) as [k Hk]. exists (idx_add a b). split; [|apply in_map_iff; exists (a, b, k); auto].
      apply in_degrees_below. rewrite <- (splits_degree _ _ _ _ Hk). lia.
Qed.

Lemma scale_act_vsum_list {X} (r : R) (g : nat -> K) a (G : X -> E) l :
  (r *: act_mono idx_dim g a (vsum_list G l) == vsum_list (fun b => r *: act_mono idx_dim g a (G b)) l)%V.
Proof.
  induction l as [|b l IH]; cbn [vsum_list fold_right]; [rewrite act_mono_vzero; apply vscale_vzero|].
  rewrite act_mono_add, vscale_addr. apply vadd_proper; [reflexivity|exact IH].
Qed.

Lemma germ_partial_split (x h : point) N : (forall i, (i < idx_dim (J := J))%nat -> crd x i == crd h i + crd c i) ->
  germ_partial f x N == vsum_list (fun a => (inv_idx_fact a *: act_mono idx_dim (crd h) (to_mi a) (S a (N - degree a)))%V) (below N).
Proof.
  intros Hxh. rewrite germ_partial_terms, (vsum_list_ext_in _ _ _ (fun n _ => germ_term_split (germ_coeffs f) x h n Hxh)).
  rewrite <- vsum_list_flat_map, (vsum_list_perm _ _ _ (double_sum_perm N)), vsum_list_flat_map.
  apply vsum_list_ext. intros a. rewrite vsum_list_map, scale_act_vsum_list. reflexivity.
Qed.

Lemma germ_partial_expansion (x h : point) N : (forall i, (i < idx_dim (J := J))%nat -> crd x i == crd h i + crd c i) ->
  coords_le h (inject_Q (rho / 4)) -> `|germ_partial f x N - germ_partial germ_expansion h N| <= q N * M.
Proof.
  intros Hxh Hh. pose proof (germ_bound_nonneg f) as M0. rewrite (germ_partial_split x h N Hxh), (germ_partial_terms germ_expansion).
  apply (le_of_inv2_mul _ _ (qnat (length (below N)) * germ_bound f) (Qmult_le_0_compat _ _ (qnat_nonneg _) M0)). intros m.
  apply (le_trans _ _ _ (norm_vsum_list_vsub _ _ _)).
  set (k := fun a : J => (3 * (N + m) - (N - degree a))%nat).
  apply (le_trans _ (lsum (fun a => W a * `|S a (N - degree a + k a) - S a (N - degree a)| + npow inv2 m * M) (below N))).
  - apply lsum_le. intros a _. unfold germ_term at 2. cbn [germ_coeffs germ_expansion].
    rewrite <- vscale_vsub.
    assert (Ed : (act_mono idx_dim (crd h) (to_mi a) (S a (N - degree a)) - act_mono idx_dim (crd h) (to_mi a) (expansion_coeffs a)
      == act_mono idx_dim (crd h) (to_mi a) (S a (N - degree a) - expansion_coeffs a))%V)
      by (rewrite !act_mono_monomial, <- act_vsub_r; reflexivity).
    rewrite Ed. pose proof (norm_germ_term (fun _ => (S a (N - degree a) - expansion_coeffs a)%V) h (rho / 4) a (Qlt_le_weak _ _ rho4_pos) Hh) as T.
    apply (le_trans _ _ _ T). rewrite mulC.
    apply (le_trans _ (W a * (`|S a (N - degree a + k a) - S a (N - degree a)| + `|expansion_coeffs a - S a (3 * (N + m))|))).
    + apply mul_le_compat_pos; [apply weight_nonneg, Qlt_le_weak, rho4_pos|].
      replace (N - degree a + k a)%nat with (3 * (N + m))%nat by (unfold k; lia).
      rewrite (norm_vsub_sym _ (expansion_coeffs a)), addC. apply norm_vsub_triangle.
    + rewrite distrL. apply le_le_plus_le; [apply le_refl|]. apply (le_trans _ _ _ (expansion_coeffs_spec a (N + m))).
      rewrite !(mulC _ M). apply mul_le_compat_pos; [apply inject_Q_nonneg, M0|apply npow_inv2_anti; lia].
  - rewrite lsum_add, lsum_const, archimedean.Qmult. apply le_le_plus_le.
    + apply (partial_tails (below N) (fun a => N - degree a)%nat k N (of_degrees_nodup 0 N)). intros a _. cbv beta. lia.
    + setoid_replace (inject_Q (qnat (length (below N))) * (npow inv2 m * M)) with (npow inv2 m * (inject_Q (qnat (length (below N))) * M)) by ring. apply le_refl.
Qed.

Lemma germ_eval_expansion (x h : point) Hx Hh : (forall i, (i < idx_dim (J := J))%nat -> crd x i == crd h i + crd c i) ->
  germ_eval f x Hx == germ_eval germ_expansion h Hh.
Proof.
  intros Hxh. pose proof (germ_bound_nonneg f) as M0. apply vsub_eq.
  apply (le_of_inv2_mul _ _ (germ_bound f + germ_bound f + germ_bound f)); [lra|]. intros m. rewrite addC, add0.
  assert (Hh4 : coords_le h (inject_Q (rho / 4))).
  { intros i Hi. apply (le_trans _ _ _ (Hh i Hi)), archimedean.Qle. cbn [germ_radius germ_expansion]. pose proof rho4_pos.
    apply Qle_shift_div_r; [reflexivity|lra]. }
  assert (A : npow inv2 (3 * m) <= (npow inv2 m : R)) by (apply npow_inv2_anti; lia).
  assert (P : forall u : R, u <= npow inv2 m -> u * M <= npow inv2 m * M)
    by (intros u Hu; rewrite !(mulC _ M); apply mul_le_compat_pos; [apply inject_Q_nonneg, M0|exact Hu]).
  rewrite !archimedean.Qplus, !distrL.
  apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial germ_expansion h (3 * m)) _)). apply le_le_plus_le.
  - apply (le_trans _ _ _ (norm_vsub_triangle _ (germ_partial f x (3 * m)) _)). apply le_le_plus_le.
    + apply (le_trans _ _ _ (germ_eval_spec f x Hx (3 * m))), P, A.
    + apply (le_trans _ _ _ (germ_partial_expansion x h (3 * m) Hxh Hh4)), P, q_three.
  - rewrite norm_vsub_sym. apply (le_trans _ _ _ (germ_eval_spec germ_expansion h Hh (3 * m))), P, A.
Qed.
End Expansion.

(** * Germs are analytic *)
Theorem germ_analytic `{CR : ConstructiveReals} {J : Type} `{IndexSet J} {K : Type} `{NormedAlgebra (CR := CR) K}
  {E : Type} `{BanachSpace (CR := CR) E} `{!NormedModule (CR := CR) K E} (f : germ (J := J) (E := E)) (F : K ^ idx_dim -> E) :
  (forall x Hx, F x == germ_eval f x Hx) ->
  analytic_on (in_half_radius f) F.
Proof.
  intros HF c Hc. exists (germ_expansion f c Hc). intros x Hx Dx. rewrite (HF x Dx). apply germ_eval_expansion.
  intros i Hi. rewrite vsub_nth, alg_add by exact Hi. apply vadd_vsub.
Qed.
