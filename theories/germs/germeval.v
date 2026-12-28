(*
   Evaluation of germs, and analytic functions

   Definitions:
     germ_partial g x N == the partial sum of g at x of degree < N
     in_half_radius g x == |x_i| <= rho / 2 for all i
     germ_eval g x Hx == the value of g at such a point x
     analytic_on D f == around every point c of D, f is given on D by a germ g, i.e.
         f(x) = g(x - c) for |x_i - c_i| <= rho / 2; here f : K^d -> E for a normed
         algebra K and a complete space E

   Main results:
     germ_eval_spec : the partial sum of degree < N is within M 2^-N of the value
     germ_eval_bound : the value is bounded by M
     germ_eval_lipschitz : the value is Lipschitz in x with constant M / rho
     germ_eval_unique : a point within C 2^-N of every partial sum is the value
     germ_eval_add, germ_eval_mul : (f + g)(x) = f(x) + g(x) and (f g)(x) = f(x) g(x)
*)
From Stdlib Require Import Permutation Qminmax ZArith QArith Qpower Qround Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers multiindex hurwitz normedspace germ.
Import ListNotations.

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
