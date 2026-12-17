(* Evaluation of germs.
   A germ g = (c, rho, M) (germ.v) with coefficients in a Banach space E is evaluated at a
   point x : K^d (d the dimension of the index set), where K acts boundedly on E
   (BoundedAction, normedspace.v), and |x_i| <= rho/2, as the limit of
     germ_partial g x N = sum_{n < N} sum_{|a| = n} x^a c_a / a!,
   where x^a c_a applies x_i to c_a a_i times.  The block of degree n has norm <= M 2^-n,
   so the limit exists and |germ_eval g x - germ_partial g x N| <= M 2^-N.
   For K = R these are real points; for K = E a normed algebra acting on itself, points
   in E^d.  In one variable at a real t the partial sums are those of the power series
   sum_n t^n c_n / n! (germ_partial_ps_sum). *)
From Stdlib Require Import ZArith QArith Qpower Qround Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers tuple maxnorm indexset normedspace germ psderivative.
Import ListNotations.



Section GermEval.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.



Context {J : Type} `{IndexSet J}.
Context {K : Type} `{NormedSpace (CR := CR) K}.
Context {E : Type} `{BanachSpace (CR := CR) E} `{!BoundedAction (CR := CR) K E}.
Local Notation point := (K ^ (idx_dim (J := J))).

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

(* x^a y = x_0^(a_0) (... (x_(d-1)^(a_(d-1)) y)) for the coordinates x_i = f i *)
Fixpoint act_mono (d : nat) (f : nat -> K) : multi_index d -> E -> E :=
  match d return multi_index d -> E -> E with
  | O => fun _ y => y
  | S d' => fun a y => act_pow (f 0%nat) (fst a) (act_mono d' (fun i => f (S i)) (snd a) y)
  end.

Lemma act_mono_proper d (f : nat -> K) (b : multi_index d) y y' : y == y' -> act_mono d f b y == act_mono d f b y'.
Proof.
  revert f; induction d as [|d IH]; intros f Ey; simpl; [exact Ey|].
  apply act_pow_proper, IH, Ey.
Qed.

Lemma act_mono_zero d (f : nat -> K) y : act_mono d f (mi0 d) y == y.
Proof. revert f; induction d as [|d IH]; intros f; simpl; [reflexivity|]. apply IH. Qed.

Lemma act_mono_bound d f a y s : 0 <= s -> (forall i, (i < d)%nat -> `|f i| <= s) ->
  `|act_mono d f a y| <= npow s (mi_degree d a) * `|y|.
Proof.
  revert f; induction d as [|d IH]; intros f Hs Hf; simpl.
  - rewrite mulC, mul1; apply le_refl.
  - eapply le_trans; [apply act_pow_bound; [exact Hs|apply Hf; lia]|].
    rewrite npow_plus, mulA. apply mul_le_compat_pos; [apply npow_pos, Hs|].
    apply IH; [exact Hs|intros i Hi; apply Hf; lia].
Qed.

(* the terms c_a x^a / a! and the partial sums *)
Definition inv_idx_fact (a : J) : R := inject_Q (/ inject_Z (Z.of_nat (idx_fact a))).

Definition germ_term (c : J -> E) (x : point) (a : J) : E :=
  vscale (inv_idx_fact a) (act_mono idx_dim (fun i => tuple_nth i x vzero) (to_mi a) (c a)).

(* all coordinates of x are at most s *)
Definition coords_le (x : point) (s : R) := forall i, (i < idx_dim (J := J))%nat -> `|tuple_nth i x vzero| <= s.

Definition germ_block (g : germ) (x : point) (n : nat) : E :=
  vsum_list (germ_term (germ_coeffs g) x) (of_degree n).

Definition germ_partial (g : germ) (x : point) (N : nat) : E :=
  vsum_list (germ_block g x) (seq 0 N).

Lemma germ_bound_nonneg (g : germ (J := J) (E := E)) : (0 <= germ_bound g)%Q.
Proof. apply Qle_of; rewrite Q0; apply (germ_l1 g []), NoDup_nil. Qed.

(* the hypothesis |x| <= rho/2 of the evaluation *)
Definition in_half_radius (g : germ (J := J) (E := E)) (x : point) :=
  coords_le x (inject_Q (germ_radius g / 2)).

(* a term of degree >= N is bounded by 2^-N times its weight at rho *)
Lemma germ_term_bound c rho x a N : (0 <= rho)%Q -> coords_le x (inject_Q (rho / 2)) ->
  (N <= degree a)%nat ->
  `|germ_term c x a| <= npow inv2 N * (`|c a| * inject_Q (hurwitz_weight rho a)).
Proof.
  intros Hr Hx Ha; unfold germ_term; rewrite norm_scale.
  assert (Hf : 0 <= inv_idx_fact a)
    by (unfold inv_idx_fact; rewrite <- Q0; apply Qle, Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia).
  assert (Hrho : 0 <= (inject_Q rho : R)) by (rewrite <- Q0; apply Qle, Hr).
  (* rho/2 = rho / 2 in R, and the weight rho^|a| / a! in R *)
  assert (Hhalf : inject_Q (rho / 2) == inv2 * (inject_Q rho : R)).
  { pose proof (npow_inv2 (R := CR) 1) as I; cbn [npow two_pow] in I; rewrite mul1 in I.
    rewrite I, <- archimedean.Qmult; apply injectQ_proper; unfold Qdiv; apply Qmult_comm. }
  assert (W : inject_Q (hurwitz_weight rho a) == npow (inject_Q rho) (degree a) * inv_idx_fact a).
  { unfold hurwitz_weight, inv_idx_fact, Qdiv; rewrite archimedean.Qmult, npow_inject_Qpower; reflexivity. }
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
Variables (g : germ (J := J) (E := E)) (x : point).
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

(* a real t as a point of R^1 *)
Definition real_point (t : R) : R^1 := tuple_cons t nil_tuple.

Lemma in_half_radius_real (g : germ (J := nat) (E := E)) t :
  abs t <= inject_Q (germ_radius g / 2) -> in_half_radius (K := R) g (real_point t).
Proof.
  intros Ht [|i] Hi; [|cbn in Hi; lia]. unfold real_point. cbn [idx_dim nat_IndexSet].
  rewrite tuple_nth_cons_hd. exact Ht.
Qed.

Lemma act_pow_real (t : R) n (y : E) : act_pow t n y == vscale (npow t n) y.
Proof.
  induction n as [|n IH]; simpl; [symmetry; apply vscale1|].
  change (vscale t (act_pow t n y) == vscale (t * npow t n) y).
  rewrite IH, vscale_mul; reflexivity.
Qed.

(* the Taylor coefficients c_n / n! of a germ in one variable *)
Definition germ_taylor (g : germ (J := nat) (E := E)) n : E :=
  vscale (inject_Q (1 # Pos.of_nat (fact n))) (germ_coeffs g n).

Theorem germ_partial_ps_sum (g : germ (J := nat) (E := E)) (t : R) N :
  germ_partial g (real_point t) N == vps_sum (germ_taylor g) t N.
Proof.
  unfold germ_partial, vps_sum, vsum; induction (seq 0 N) as [|n l IH]; [reflexivity|].
  cbn [vsum_list]; rewrite IH; apply vadd_proper; [|reflexivity].
  unfold germ_block, germ_term, germ_taylor; rewrite nat_of_degree; cbn [vsum_list].
  rewrite vadd0. cbn [to_mi nat_IndexSet idx_dim act_mono fst snd].
  unfold real_point; rewrite tuple_nth_cons_hd, act_pow_real, <- !vscale_mul.
  apply vscale_proper; [rewrite inv_idx_fact_nat; ring|reflexivity].
Qed.

(* the value is the limit of the usual partial sums *)
Corollary germ_eval_ps_sum (g : germ (J := nat) (E := E)) t Ht N :
  `|vsub (germ_eval g (real_point t) Ht) (vps_sum (germ_taylor g) t N)| <= npow inv2 N * inject_Q (germ_bound g).
Proof. rewrite <- germ_partial_ps_sum; apply (germ_eval_spec g (real_point t) Ht N). Qed.

End OneVariable.
