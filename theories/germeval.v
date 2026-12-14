(* Evaluation of analytic germs.
   A germ g = (c, rho, M) (germ.v) is evaluated at x with |x| <= rho/2 as the limit of
     germ_partial g x N = sum_{n < N} sum_{|a| = n} x^a / a! * c_a.
   The block of degree n has norm <= M 2^-n, so the limit exists in any Banach space
   and |germ_eval g x - germ_partial g x N| <= M 2^-N.  The monomials x^a come from
   a class Monomials J X (instances: t^n on R, and x^a on R^d with the max norm).
   For J = nat, X = R the partial sums are ps_sum of c_n / n! (germ_partial_ps_sum). *)
From Stdlib Require Import ZArith QArith Qpower Qround Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple maxnorm indexset normedspace germ psderivative.
Import ListNotations.

Section Monomials.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* x^a for points x of a normed space X, bounded by |x|^|a| and multiplicative
   along the splits a = b + c *)
Class Monomials (J X : Type) `{IndexSet J} `{NormedSpace (CR := CR) X} := {
  monomial : X -> J -> R;
  monomial_proper :: Proper (equiv ==> eq ==> equiv) monomial;
  monomial_bound x a : abs (monomial x a) <= npow (`|x|) (degree a);
  monomial_mul x a b c k : In (b, c, k) (splits a) -> monomial x b * monomial x c == monomial x a
}.

Lemma abs_of_npow (x : R) n : abs (npow x n) == npow (abs x) n.
Proof.
  induction n as [|n IH]; simpl; [apply abs_pos, le_0_1|].
  rewrite abs_mult, IH; reflexivity.
Qed.

#[local] Instance npow_proper_both : Proper (equiv ==> eq ==> equiv) (@npow R _ _).
Proof. intros x y E n m <-; apply (npow_proper n), E. Qed.

Lemma npow_le_compat (x y : R) n : 0 <= x -> x <= y -> npow x n <= npow y n.
Proof.
  intros Hx Hy; induction n as [|n IH]; simpl; [apply le_refl|].
  apply mul_le_le_compat_pos; auto using npow_pos.
Qed.

(* one variable: t^n *)
#[global] Instance nat_real_Monomials : Monomials nat R.
Proof.
  refine {| monomial := fun t n => npow t n; monomial_proper := npow_proper_both |}.
  - intros x n; rewrite nat_degree, abs_of_npow; apply le_refl.
  - intros x a b c k Hin; apply splits_add in Hin; subst a.
    rewrite <- npow_plus; reflexivity.
Defined.

(* N^d: the product of f(i)^(a_i) over the entries of a *)
Fixpoint mono_from (d : nat) (f : nat -> R) : multi_index d -> R :=
  match d return multi_index d -> R with
  | O => fun _ => 1
  | S d' => fun a => npow (f 0%nat) (fst a) * mono_from d' (fun i => f (S i)) (snd a)
  end.

Lemma mono_from_ext d f g a :
  (forall i, (i < d)%nat -> f i == g i) -> mono_from d f a == mono_from d g a.
Proof.
  revert f g; induction d as [|d IH]; intros f g Hfg; simpl; [reflexivity|].
  rewrite (Hfg 0%nat) by lia; rewrite (IH (snd a) (fun i => f (S i)) (fun i => g (S i))); [reflexivity|].
  intros i Hi; apply Hfg; lia.
Qed.

Lemma mono_from_bound d f s a : 0 <= s -> (forall i, (i < d)%nat -> abs (f i) <= s) ->
  abs (mono_from d f a) <= npow s (mi_degree d a).
Proof.
  revert f; induction d as [|d IH]; intros f Hs Hf; simpl.
  - rewrite abs_pos by apply le_0_1; apply le_refl.
  - rewrite npow_plus, abs_mult, abs_of_npow.
    apply mul_le_le_compat_pos; [apply npow_pos, abs_nonneg|apply abs_nonneg| |].
    + apply npow_le_compat; [apply abs_nonneg|apply Hf; lia].
    + apply IH; [exact Hs|intros i Hi; apply Hf; lia].
Qed.

Lemma mono_from_add d f b c : mono_from d f b * mono_from d f c == mono_from d f (mi_add d b c).
Proof.
  revert f; induction d as [|d IH]; intros f; simpl; [ring|].
  rewrite <- IH, npow_plus; ring.
Qed.

#[global] Instance multi_index_tuple_Monomials d : Monomials (multi_index d) (R^d).
Proof.
  refine {| monomial := fun x a => mono_from d (fun i => x \_ i) a |}.
  - intros x y E a b <-; apply mono_from_ext; intros i Hi.
    apply (tuple_nth_ext2 _ _ 0 0 E i Hi).
  - intros x a; apply mono_from_bound; [apply max_norm_nonneg|].
    intros i Hi; apply abs_le_max_norm, Hi.
  - intros x a b c k Hin; apply splits_add in Hin; subst a; apply mono_from_add.
Defined.
End Monomials.

(* rational facts about powers of 1/2 *)
Lemma Qpower_half n : ((1 # 2) ^ Z.of_nat n == 1 # two_pow n)%Q.
Proof.
  induction n as [|n IH]; [reflexivity|].
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
  rewrite Qpower_plus' by lia; rewrite IH; unfold Qeq; simpl; lia.
Qed.

Lemma two_pow_le n m : (n <= m)%nat -> (Z.pos (two_pow n) <= Z.pos (two_pow m))%Z.
Proof.
  intros Hnm; rewrite !two_pow_Z; apply Z.pow_le_mono_r; lia.
Qed.

(* 2^-p q <= 1 for p = ceil q *)
Lemma two_pow_ceiling q : (QArith_base.Qmult (1 # two_pow (Z.to_nat (Qceiling q))) q <= 1)%Q.
Proof.
  set (p := Z.to_nat (Qceiling q)).
  assert (Hq : (q <= inject_Z (Z.pos (two_pow p)))%Q).
  { apply (Qle_trans _ _ _ (Qle_ceiling q)); rewrite <- Zle_Qle.
    pose proof (two_pow_ge p); unfold p in *; lia. }
  rewrite Qmult_comm; change (q * (1 # two_pow p))%Q with (q / inject_Z (Z.pos (two_pow p)))%Q.
  apply Qle_shift_div_r; [reflexivity|]; rewrite Qmult_1_l; exact Hq.
Qed.

Section GermEval.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* 2^-m <= eps for m = denominator of eps *)
Lemma inv2_den_le eps : (0 < eps)%Q -> npow (inv2 : R) (Pos.to_nat (Qden eps)) <= inject_Q eps.
Proof.
  intros Heps; rewrite npow_inv2; apply Qle.
  pose proof (two_pow_ge (Pos.to_nat (Qden eps))) as Ht; rewrite positive_nat_Z in Ht.
  destruct eps as [en ed]; unfold Qlt in Heps; unfold QArith_base.Qle; simpl in *; nia.
Qed.

(* <= is closed: an error 2^-m for every m can be dropped *)
Lemma le_of_inv2 (u v : R) : (forall m, u <= v + npow inv2 m) -> u <= v.
Proof.
  intros Huv; apply le_closed; intros eps Heps.
  apply (le_trans _ _ _ (Huv (Pos.to_nat (Qden eps)))).
  apply le_le_plus_le; [apply le_refl|apply inv2_den_le, Heps].
Qed.

Lemma npow_inv2_anti n m : (n <= m)%nat -> npow (inv2 : R) m <= npow inv2 n.
Proof.
  intros Hnm; rewrite !npow_inv2; apply Qle; unfold QArith_base.Qle; simpl.
  pose proof (two_pow_le n m Hnm); lia.
Qed.

Lemma inv2_ceiling q : npow (inv2 : R) (Z.to_nat (Qceiling q)) * inject_Q q <= 1.
Proof. rewrite npow_inv2, <- Qmult, <- Q1; apply Qle, two_pow_ceiling. Qed.

Context {J : Type} `{IndexSet J}.
Context {X : Type} `{NormedSpace (CR := CR) X} `{!Monomials (CR := CR) J X}.
Context {E : Type} `{BanachSpace (CR := CR) E}.



(* the terms x^a / a! c_a and the partial sums *)
Definition inv_idx_fact (a : J) : R := inject_Q (/ inject_Z (Z.of_nat (idx_fact a))).

Definition germ_term (c : J -> E) (x : X) (a : J) : E := vscale (monomial x a * inv_idx_fact a) (c a).

Definition germ_block (g : germ) (x : X) (n : nat) : E :=
  vsum_list (germ_term (germ_coeffs g) x) (of_degree n).

Definition germ_partial (g : germ) (x : X) (N : nat) : E :=
  vsum_list (germ_block g x) (seq 0 N).

Lemma germ_bound_nonneg (g : germ (J := J) (E := E)) : (0 <= germ_bound g)%Q.
Proof. apply Qle_of; rewrite Q0; apply (germ_l1 g []), NoDup_nil. Qed.

(* the hypothesis |x| <= rho/2 of the evaluation *)
Definition in_half_radius (g : germ (J := J) (E := E)) (x : X) :=
  `|x| <= inject_Q (germ_radius g / 2).

(* a term of degree >= N is bounded by 2^-N times its weight at rho *)
Lemma germ_term_bound c rho x a N : (0 <= rho)%Q -> `|x| <= inject_Q (rho / 2) ->
  (N <= degree a)%nat ->
  `|germ_term c x a| <= npow inv2 N * (`|c a| * inject_Q (hurwitz_weight rho a)).
Proof.
  intros Hr Hx Ha; unfold germ_term; rewrite norm_scale, abs_mult.
  assert (Hf : (0 <= / inject_Z (Z.of_nat (idx_fact a)))%Q).
  { apply Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia. }
  (* |x^a| <= (rho/2)^|a| *)
  assert (Hm : abs (monomial x a) <= inject_Q ((rho / 2) ^ Z.of_nat (degree a))).
  { apply (le_trans _ _ _ (monomial_bound x a)); clear Ha.
    induction (degree a) as [|n IH]; [apply le_refl|].
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia.
    rewrite (Qpower_plus' (rho / 2)) by lia; change ((rho / 2) ^ 1)%Q with (rho / 2)%Q.
    simpl npow; rewrite Qmult, mulC.
    apply mul_le_le_compat_pos; auto using norm_nonneg, npow_pos. }
  (* (rho/2)^|a| / a! <= 2^-N rho^|a| / a! *)
  assert (Hw : (QArith_base.Qmult ((rho / 2) ^ Z.of_nat (degree a))
                  (/ inject_Z (Z.of_nat (idx_fact a)))
                <= QArith_base.Qmult (1 # two_pow N) (hurwitz_weight rho a))%Q).
  { unfold hurwitz_weight, Qdiv; rewrite Qmult_power, Qpower_half.
    set (w := (rho ^ Z.of_nat (degree a) * / inject_Z (Z.of_nat (idx_fact a)))%Q).
    apply (Qle_trans _ ((1 # two_pow (degree a)) * w)%Q);
      [apply Qle_lteq; right; unfold w; ring|].
    apply Qmult_le_compat_r; [|apply Qmult_le_0_compat; [now apply Qpower_0_le|exact Hf]].
    unfold QArith_base.Qle; simpl; pose proof (two_pow_le N (degree a) Ha); lia. }
  assert (Hf' : 0 <= inv_idx_fact a) by (unfold inv_idx_fact; rewrite <- Q0; apply Qle, Hf).
  rewrite (abs_pos (inv_idx_fact a)) by exact Hf'.
  apply (le_trans _ (inject_Q ((rho / 2) ^ Z.of_nat (degree a)) * inv_idx_fact a * `|c a|)).
  - rewrite !(mulC _ (`|c a|)); apply mul_le_compat_pos; [apply norm_nonneg|].
    rewrite !(mulC _ (inv_idx_fact a)); apply mul_le_compat_pos; [exact Hf'|exact Hm].
  - unfold inv_idx_fact; rewrite <- Qmult, npow_inv2.
    setoid_replace (inject_Q (1 # two_pow N) * (`|c a| * inject_Q (hurwitz_weight rho a)))
      with (inject_Q (QArith_base.Qmult (1 # two_pow N) (hurwitz_weight rho a)) * `|c a|)
      by (rewrite Qmult; ring).
    rewrite !(mulC _ (`|c a|)); apply mul_le_compat_pos; [apply norm_nonneg|apply Qle, Hw].
Qed.

Lemma germ_terms_bound c rho x L N : (0 <= rho)%Q -> `|x| <= inject_Q (rho / 2) ->
  (forall a, In a L -> (N <= degree a)%nat) ->
  `|vsum_list (germ_term c x) L| <= npow inv2 N * weighted_sum c rho L.
Proof.
  intros Hr Hx HL; apply (le_trans _ _ _ (norm_vsum_list _ _)).
  induction L as [|a L IH]; simpl; [rewrite mul0; apply le_refl|].
  rewrite distrL; apply le_le_plus_le.
  - apply germ_term_bound; auto; apply HL; left; reflexivity.
  - apply IH; intros; apply HL; right; assumption.
Qed.

(* the indices of degrees N, ..., N + m - 1 *)
Lemma of_degrees_nodup N m : NoDup (flat_map of_degree (seq N m)).
Proof.
  apply NoDup_flat_map_disjoint; [apply seq_NoDup|intros; apply of_degree_nodup|].
  intros i j a _ _ Hi Hj; apply of_degree_spec in Hi, Hj; congruence.
Qed.

Lemma of_degrees_ge N m a : In a (flat_map of_degree (seq N m)) -> (N <= degree a)%nat.
Proof.
  rewrite in_flat_map; intros [n [Hn Ha]]; apply in_seq in Hn; apply of_degree_spec in Ha; lia.
Qed.

Lemma germ_partial_add g x N m :
  germ_partial g x (N + m)
  == vadd (germ_partial g x N) (vsum_list (germ_term (germ_coeffs g) x) (flat_map of_degree (seq N m))).
Proof.
  unfold germ_partial; rewrite seq_app, vsum_list_app, vsum_list_flat_map; reflexivity.
Qed.

Section Bounds.
Variables (g : germ (J := J) (E := E)) (x : X).
Hypothesis Hx : in_half_radius g x.
Local Notation M := (inject_Q (germ_bound g)).

Lemma germ_radius_nonneg : (0 <= germ_radius g)%Q.
Proof. apply Qlt_le_weak, germ_radius_pos. Qed.

(* the tail beyond degree N is at most M 2^-N *)
Lemma germ_partial_tail N m :
  `|vsub (germ_partial g x (N + m)) (germ_partial g x N)| <= npow inv2 N * M.
Proof.
  rewrite germ_partial_add, vsub_vadd_l.
  apply (le_trans _ _ _ (germ_terms_bound _ _ _ _ N germ_radius_nonneg Hx (of_degrees_ge N m))).
  apply mul_le_compat_pos; [apply npow_pos, inv_Sn_pos|apply germ_l1, of_degrees_nodup].
Qed.

Lemma germ_partial_bound N : `|germ_partial g x N| <= M.
Proof.
  rewrite <- (vadd0_l (germ_partial g x N)), (germ_partial_add g x 0 N); simpl germ_partial.
  rewrite !vadd0_l; apply (le_trans _ _ _ (germ_terms_bound _ _ _ _ 0 germ_radius_nonneg Hx (of_degrees_ge 0 N))).
  simpl npow; rewrite mulC, mul1; apply germ_l1, of_degrees_nodup.
Qed.

(* the partial sums from the shift k on are fast Cauchy *)
Definition germ_shift : nat := S (Z.to_nat (Qceiling (germ_bound g))).

Lemma germ_partial_fast n :
  `|vsub (germ_partial g x (germ_shift + S n)) (germ_partial g x (germ_shift + n))|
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
  { v : E | forall n, `|vsub v (germ_partial g x (germ_shift + n))| <= npow inv2 n } :=
  limit _ germ_partial_fast.
End Bounds.

(* the value of g at x *)
Definition germ_eval g x (Hx : in_half_radius g x) : E := proj1_sig (germ_eval_sig g x Hx).

Theorem germ_eval_spec g x Hx N :
  `|vsub (germ_eval g x Hx) (germ_partial g x N)| <= npow inv2 N * inject_Q (germ_bound g).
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

End GermEval.

(* One variable: the partial sums are the usual partial sums of sum_n t^n c_n / n!,
   so germ_eval is the usual evaluation of the power series, for coefficients in a
   Banach space E. *)
Section OneVariable.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma inv_idx_fact_nat n : inv_idx_fact n == (inject_Q (1 # Pos.of_nat (fact n)) : R).
Proof.
  unfold inv_idx_fact; rewrite nat_fact; apply injectQ_proper.
  rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0; rewrite positive_nat_Z.
  reflexivity.
Qed.

Context {E : Type} `{BanachSpace (CR := CR) E}.

(* the Taylor coefficients c_n / n! of a germ in one variable *)
Definition germ_taylor (g : germ (J := nat) (E := E)) n : E :=
  vscale (inject_Q (1 # Pos.of_nat (fact n))) (germ_coeffs g n).

Theorem germ_partial_ps_sum (g : germ (J := nat) (E := E)) (t : R) N :
  germ_partial g t N == vps_sum (germ_taylor g) t N.
Proof.
  unfold germ_partial, vps_sum, vsum; induction (seq 0 N) as [|n l IH]; [reflexivity|].
  cbn [vsum_list]; rewrite IH; apply vadd_proper; [|reflexivity].
  unfold germ_block, germ_term, germ_taylor; rewrite nat_of_degree; cbn [vsum_list].
  rewrite vadd0, <- vscale_mul; apply vscale_proper; [|reflexivity].
  cbn [monomial nat_real_Monomials]. rewrite inv_idx_fact_nat; ring.
Qed.

(* the value is the limit of the usual partial sums *)
Corollary germ_eval_ps_sum (g : germ (J := nat) (E := E)) t Ht N :
  `|vsub (germ_eval g t Ht) (vps_sum (germ_taylor g) t N)| <= npow inv2 N * inject_Q (germ_bound g).
Proof. rewrite <- germ_partial_ps_sum; apply (germ_eval_spec g t Ht N). Qed.

Corollary germ_eval_converges (g : germ (J := nat) (E := E)) t Ht :
  vconverges_to (vps_sum (germ_taylor g) t) (germ_eval g t Ht).
Proof.
  intros eps Heps; set (p := Z.to_nat (Qceiling (germ_bound g))).
  exists (p + Pos.to_nat (Qden eps))%nat; intros N HN.
  apply (le_trans _ _ _ (germ_eval_ps_sum g t Ht N)).
  apply (le_trans _ (npow inv2 (p + Pos.to_nat (Qden eps))%nat * inject_Q (germ_bound g))).
  { apply (mul_le_le_compat_pos (npow_pos _ _ (inv_Sn_pos 1))); [|apply npow_inv2_anti, HN|apply le_refl].
    rewrite <- Q0; apply Qle, germ_bound_nonneg. }
  rewrite npow_plus.
  setoid_replace (npow inv2 p * npow inv2 (Pos.to_nat (Qden eps)) * inject_Q (germ_bound g))
    with (npow (inv2 : R) (Pos.to_nat (Qden eps)) * (npow inv2 p * inject_Q (germ_bound g))) by ring.
  apply (le_trans _ (npow (inv2 : R) (Pos.to_nat (Qden eps)) * 1)).
  - apply mul_le_compat_pos; [apply npow_pos, inv_Sn_pos|apply inv2_ceiling].
  - rewrite mul1; apply inv2_den_le, Heps.
Qed.

(* geometric decay of the terms: if |t^n c_n / n!| <= K th^n with 2 th <= 1, then the value
   is within 2 K th^N of the partial sum of the first N terms *)
Theorem germ_eval_geometric (g : germ (J := nat) (E := E)) t Ht (K th : R) N :
  0 <= th -> (1 + 1) * th <= 1 ->
  (forall n, `|vscale (npow t n) (germ_taylor g n)| <= K * npow th n) ->
  `|vsub (germ_eval g t Ht) (vps_sum (germ_taylor g) t N)| <= (1 + 1) * K * npow th N.
Proof.
  intros Th0 Th1 Hc.
  set (c := germ_taylor g).
  assert (K0 : 0 <= K).
  { pose proof (Hc 0%nat) as H0. cbn [npow] in H0. rewrite mul1 in H0. exact (le_trans _ _ _ (norm_nonneg _) H0). }
  (* |s m - s N| <= 2 K th^N - 2 K th^m for m >= N *)
  assert (Tail : forall m, (N <= m)%nat ->
    `|vsub (vps_sum c t m) (vps_sum c t N)| <= (1 + 1) * K * npow th N - (1 + 1) * K * npow th m).
  { intros m HNm. induction HNm.
    - rewrite vsub_diag, norm_vzero.
      setoid_replace ((1 + 1) * K * npow th N - (1 + 1) * K * npow th N) with (0 : R) by ring.
      apply le_refl.
    - unfold vps_sum at 1. rewrite vsum_S. fold (vps_sum c t m). rewrite vsub_vadd_r.
      apply (le_trans _ _ _ (norm_triangle _ _)).
      apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ IHHNm (Hc m))).
      apply le_iff_le0. cbn [npow].
      setoid_replace ((1 + 1) * K * npow th N - (1 + 1) * K * (th * npow th m)
                      - ((1 + 1) * K * npow th N - (1 + 1) * K * npow th m + K * npow th m))
        with (K * npow th m * (1 - (1 + 1) * th)) by ring.
      apply mul_pos_pos; [apply mul_pos_pos; [exact K0|apply npow_pos, Th0]|].
      apply le_iff_le0 in Th1. exact Th1. }
  apply le_of_inv2; intros m.
  set (p := Z.to_nat (Qceiling (germ_bound g))).
  set (m' := (N + m + p)%nat).
  pose proof (germ_eval_ps_sum g t Ht m') as Ev. fold c in Ev.
  apply (le_trans _ _ _ (norm_vsub_triangle _ (vps_sum c t m') _)). rewrite addC. apply le_le_plus_le.
  - apply (le_trans _ _ _ (Tail m' ltac:(unfold m'; lia))).
    apply le_iff_le0.
    setoid_replace ((1 + 1) * K * npow th N - ((1 + 1) * K * npow th N - (1 + 1) * K * npow th m'))
      with ((1 + 1) * K * npow th m') by ring.
    apply mul_pos_pos; [apply mul_pos_pos; [apply (le_trans _ 1); [apply le_0_1|];
      setoid_replace (1 : R) with (1 + 0) at 1 by ring; apply le_le_plus_le; [apply le_refl|apply le_0_1]|exact K0]|].
    apply npow_pos, Th0.
  - apply (le_trans _ _ _ Ev). unfold m'. rewrite npow_plus.
    setoid_replace (npow inv2 (N + m) * npow inv2 p * inject_Q (germ_bound g))
      with (npow (inv2 : R) (N + m) * (npow inv2 p * inject_Q (germ_bound g))) by ring.
    apply (le_trans _ (npow (inv2 : R) (N + m) * 1)).
    + apply mul_le_compat_pos; [apply npow_pos, inv_Sn_pos|apply inv2_ceiling].
    + rewrite mul1. apply npow_inv2_anti. lia.
Qed.
End OneVariable.
