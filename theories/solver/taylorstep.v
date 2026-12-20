(* The step of the solver from derivative polynomials computed once in advance.
   The Taylor sum of order N from the derivative polynomials P_n = L_p^n(x_i) of p, evaluated
   at y, is y_i plus the partial sum of the solution germ of p shifted to y (polystep.v).
   Over a complete normed algebra E: taylor_error, its distance to the step value, and
   taylor_increment, its distance to y_i.  Over the reals the Taylor sum is the solver's
   taylor_value (taylor_value_terms). *)
From Stdlib Require Import Psatz List Ring ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers tuple polynomial combinatorics liederiv polyivp psderivative germeval qpower seriesproduct clamp polystep formalsolution.
Require Import normedspace normedalgebra taylorseries.
Open Scope algebra_scope.

(* shifting a polynomial system x |-> x + y0 commutes with Lie derivatives *)
Section Shift.
Context `{A_semiRing : SemiRing}.
Add Ring SRing: (ComSemiRingTheory (A := A)).

(* composition distributes over finite sums *)
Lemma mpoly_composition_sum {m n} (f : nat -> @mpoly A m) (g : (@mpoly A (S n))^m) i :
  mpoly_composition (sum f i) g == sum (fun j => mpoly_composition (f j) g) i.
Proof.
  induction i; [apply composition_zero; reflexivity|].
  rewrite !sum_S, poly_composition_plus_comp, IHi; reflexivity.
Qed.

Lemma sum_delta {d} (X : nat -> @mpoly A (S d)) (j m : nat) : (j < m)%nat -> (m <= S d)%nat ->
  sum (fun k => D[j] (poly_comp1 (m := S d) k) * X k) m == X j.
Proof.
  intros Hjm Hm.
  induction m; [lia|].
  rewrite sum_S.
  assert (Z : forall l, (l <= S d)%nat -> (forall k, (k < l)%nat -> j <> k) ->
                   sum (fun k => D[j] (poly_comp1 (m := S d) k) * X k) l == 0).
  { intros l Hl Hne. induction l; [reflexivity|].
    rewrite sum_S, poly_comp_diff0 by (apply Hne; lia).
    rewrite IHl by (try lia; intros; apply Hne; lia).
    rewrite mulC, mul0, add0. reflexivity. }
  destruct (PeanoNat.Nat.eq_dec j m).
  - subst. rewrite poly_comp_diff1 by lia.
    rewrite Z by (try lia; intros; lia).
    rewrite addC, add0, mulC, mul1. reflexivity.
  - rewrite IHm by lia. rewrite poly_comp_diff0 by auto.
    rewrite mulC, mul0, add0. reflexivity.
Qed.

(* derivatives commute with the shift x |-> x + y0 *)
Lemma pdiff_shift {d} (y0 : A^(S d)) (tau : (@mpoly A (S d))^(S d))
  (Htau : forall i, (i < S d)%nat -> tau\_i == poly_comp1 i + const_to_mpoly (S d) y0\_i)
  (g : @mpoly A (S d)) j : (j < S d)%nat -> D[j] (mpoly_composition g tau) == mpoly_composition (D[j] g) tau.
Proof.
  intros Hj.
  setoid_rewrite mpoly_pdiff_chain.
  transitivity (sum (fun k => D[j] (poly_comp1 (m := S d) k) * mpoly_composition (poly_pdiff k g) tau) (S d)).
  - apply sum_ext; intros k Hk.
    apply mult_poly_proper; [|reflexivity].
    rewrite Htau by lia.
    rewrite poly_pdiff_plus, poly_pdiff_const, add0. reflexivity.
  - rewrite (sum_delta (fun k => mpoly_composition (poly_pdiff k g) tau)) by lia. reflexivity.
Qed.

(* the derivative polynomials of the shifted system are the shifted derivative polynomials *)
Lemma iter_shift {d} (y0 : A^(S d)) (tau : (@mpoly A (S d))^(S d))
  (Htau : forall i, (i < S d)%nat -> tau\_i == poly_comp1 i + const_to_mpoly (S d) y0\_i)
  (f : (@mpoly A (S d))^(S d)) i n : (i < S d)%nat ->
  Nat.iter (S n) (lie_deriv (tuple_map (fun q => mpoly_composition q tau) f)) (poly_comp1 i)
  == mpoly_composition (Nat.iter (S n) (lie_deriv f) (poly_comp1 i)) tau.
Proof.
  intros Hi.
  set (f' := tuple_map (fun q => mpoly_composition q tau) f).
  assert (step : forall n, (forall j, (j < S d)%nat -> D[j] (Nat.iter n (lie_deriv f') (poly_comp1 i)) == mpoly_composition (D[j] (Nat.iter n (lie_deriv f) (poly_comp1 i))) tau) ->
                      Nat.iter (S n) (lie_deriv f') (poly_comp1 i) == mpoly_composition (Nat.iter (S n) (lie_deriv f) (poly_comp1 i)) tau).
  { intros m IH. simpl Nat.iter. unfold lie_deriv at 1 2.
    change (sum (fun j => f'\_j * D[j] (Nat.iter m (lie_deriv f') (poly_comp1 i))) (S d) == mpoly_composition (sum (fun j => f\_j * D[j] (Nat.iter m (lie_deriv f) (poly_comp1 i))) (S d)) tau).
    rewrite mpoly_composition_sum.
    apply sum_ext; intros j Hj.
    rewrite poly_composition_mult_comp, <-IH by lia.
    unfold f'. rewrite (tuple_map_nth _ _ _ _ 0) by lia. reflexivity. }
  induction n; apply step.
  - intros j Hj. simpl Nat.iter.
    rewrite <-pdiff_shift by eauto.
    rewrite poly_comp1_composition, Htau by lia.
    setoid_rewrite poly_pdiff_plus. rewrite poly_pdiff_const, add0. reflexivity.
  - intros j Hj. rewrite IHn. apply (pdiff_shift y0); auto.
Qed.
End Shift.

Section TaylorError.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (y : E^(S d)) (i : nat) (rho : Q).
Context `{rho_pos : !QPos rho}.
Hypothesis Hi : (i < S d)%nat.

(* the Hurwitz coefficients P_n(y) of the Taylor sum *)
Definition taylor_hcoeffs n : E := (Nat.iter n (lie_deriv p) (poly_comp1 i)).[y].

Local Abbreviation tsum t N := (vsum (tterm (K_act := scalar_action) taylor_hcoeffs t) N).
Local Abbreviation ssum t N := (vsum (tterm (K_act := scalar_action) (gcoeff d p y i) t) N).

(* the Taylor sum is y_i plus the partial sum of the shifted solution *)
Lemma taylor_shift t n : tsum t (S n) == vadd (y\_i) (ssum t (S n)).
Proof.
  unfold gcoeff, fs, shift_mpoly. pose proof (gcoeff_zero d p y i Hi) as G0. unfold gcoeff, fs, shift_mpoly in G0.
  destruct (seq_to_tuple _ _) as [tau Htau] in *.
  assert (Htau' : forall j, (j < S d)%nat -> tau\_j == poly_comp1 j + const_to_mpoly (S d) y\_j)
    by (intros; rewrite Htau; auto; reflexivity).
  assert (Ey : eval_tuple_rec tau 0 == y).
  { apply (tuple_nth_ext' _ _ 0 0); intros j Hj.
    rewrite eval_tuple_rec_nth, Htau' by auto.
    rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval, vec0_nth. ring. }
  rewrite !vsum_S_fun, !tterm_real. cbn [npow]. rewrite mul1, !vscale1.
  unfold taylor_hcoeffs at 1. change (Nat.iter 0 (lie_deriv p) (poly_comp1 i)) with (poly_comp1 (m := S d) i).
  rewrite poly_comp1_eval, G0, alg_zero, vadd0_l.
  apply vadd_proper; [reflexivity|]. apply vsum_ext. intros k _. rewrite !tterm_real. apply vscale_proper; [reflexivity|].
  unfold taylor_hcoeffs. rewrite (iter_shift y tau Htau' p i k Hi), mpoly_composition_spec, Ey. reflexivity.
Qed.

(* the step value and the Taylor sum of order N differ by at most 2 rho q^(N+1)
   for q >= |t| Rb, 2 q <= 1 *)
Lemma taylor_error t (Ht : abs t <= rad d p y rho) N q : abs t * Rb d p y rho <= q -> (1 + 1) * q <= 1 ->
  `|vsub (vadd (y\_i) (tuple_nth i (sol d p y rho t) vzero)) (tsum t (S N))| <= (1 + 1) * inject_Q rho * npow q (S N).
Proof.
  intros Hq Hq2. rewrite taylor_shift, vsub_vadd, vsub_diag, vadd0_l.
  apply solution_tail_nth; auto.
  2:{ apply (le_trans _ (abs t * Rb d p y rho)); [|exact Hq]. apply mul_le_compat_pos; [apply abs_nonneg|apply Rc_le_Rb]. }
  apply (le_trans _ (abs t * Rb d p y rho)); [apply mul_pos_pos; [apply abs_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y rho) (Rc_le_Rb d p y rho))]|exact Hq].
Qed.

(* the Taylor sum differs from y_i by at most 2 rho |t| Rb for 2 |t| Rb <= 1 *)
Lemma taylor_increment t N : (1 + 1) * (abs t * Rb d p y rho) <= 1 ->
  `|vsub (tsum t (S N)) (y\_i)| <= (1 + 1) * inject_Q rho * (abs t * Rb d p y rho).
Proof.
  intros Hq. rewrite taylor_shift, vsub_vadd_l.
  set (q := abs t * Rb d p y rho) in *. set (K := (inject_Q rho : R)).
  assert (q0 : 0 <= q) by (apply mul_pos_pos; [apply abs_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y rho) (Rc_le_Rb d p y rho))]).
  assert (K0 : 0 <= K) by apply (rho_nonneg rho).
  assert (Tm : forall m, `|tterm (K_act := scalar_action) (gcoeff d p y i) t m| <= K * npow q m).
  { intros m. rewrite tterm_gcoeff, norm_scale, abs_of_npow.
    apply (le_trans _ (npow (abs t) m * (K * npow (Rc d p y rho) m))).
    { apply mul_le_compat_pos; [apply npow_pos, abs_nonneg|apply coeff_bound, Hi]. }
    setoid_replace (npow (abs t) m * (K * npow (Rc d p y rho) m)) with (K * npow (abs t * Rc d p y rho) m) by (rewrite npow_mult; ring).
    apply mul_le_compat_pos; [exact K0|].
    apply npow_monotone; [apply mul_pos_pos; [apply abs_nonneg|apply Rc_nonneg]|].
    apply mul_le_compat_pos; [apply abs_nonneg|apply Rc_le_Rb]. }
  assert (T0 : tterm (K_act := scalar_action) (gcoeff d p y i) t 0 == vzero).
  { rewrite tterm_gcoeff. unfold coeff. rewrite gcoeff_zero, alg_zero by exact Hi. rewrite !vscale_vzero. reflexivity. }
  (* |sum_(1 <= m <= n) c_m t^m| <= 2 K q - 2 K q^(n+1) *)
  assert (C : forall n, `|ssum t (S n)| <= (1 + 1) * K * q - (1 + 1) * K * npow q (S n)).
  { induction n.
    - rewrite vsum_S_fun, T0. cbn [vsum vsum_list seq]. rewrite vadd0, norm_vzero. cbn [npow].
      apply le_iff_le0. setoid_replace ((1 + 1) * K * q - (1 + 1) * K * (q * 1) - 0) with (0 : R) by ring. apply le_refl.
    - rewrite vsum_S. apply (le_trans _ _ _ (norm_triangle _ _)).
      apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ IHn (Tm (S n)))).
      apply le_iff_le0. change (npow q (S (S n))) with (q * npow q (S n)).
      setoid_replace ((1 + 1) * K * q - (1 + 1) * K * (q * npow q (S n)) - ((1 + 1) * K * q - (1 + 1) * K * npow q (S n) + K * npow q (S n)))
        with (K * npow q (S n) * (1 - (1 + 1) * q)) by ring.
      apply mul_pos_pos; [apply mul_pos_pos; [exact K0|apply npow_pos, q0]|].
      apply le_iff_le0 in Hq. exact Hq. }
  apply (le_trans _ _ _ (C N)). apply le_iff_le0.
  setoid_replace ((1 + 1) * K * q - ((1 + 1) * K * q - (1 + 1) * K * npow q (S N))) with ((1 + 1) * K * npow q (S N)) by ring.
  apply mul_pos_pos; [apply mul_pos_pos; [|exact K0]|apply npow_pos, q0].
  rewrite <- Q1, <- archimedean.Qplus. apply inject_Q_nonneg. discriminate.
Qed.
End TaylorError.

Section TaylorValue.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingV: (ComRingTheory (A := A)).

Lemma eval_poly_sum (q : @poly A) (x : A) : eval_poly q x == sum (fun i => (nth i q 0) * npow x i) (length q).
Proof.
  induction q; [reflexivity|].
  simpl. rewrite sum_S_fun, IHq.
  apply ring_eq_plus_eq; [simpl; ring|].
  rewrite sum_mult. apply sum_ext. intros. simpl. ring.
Qed.

(* over the reals the Taylor sum is the solver's taylor_value *)
Lemma taylor_value_terms {d} (f : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) n i t :
  taylor_value (taylor_list (poly_lie_deriv f) (poly_comp1 i) n) y0 t
  == vsum (tterm (K_act := scalar_action) (taylor_hcoeffs d f y0 i) t) (S n).
Proof.
  unfold taylor_value. rewrite eval_poly_sum, taylor_coeffs_length, taylor_list_length, sum_vsum.
  apply vsum_ext. intros k Hk. rewrite tterm_real.
  rewrite taylor_coeffs_nth by (rewrite taylor_list_length; auto).
  rewrite rev_nth by (rewrite taylor_list_length; auto). rewrite taylor_list_length.
  replace (S n - S k)%nat with (n - k)%nat by lia.
  rewrite taylor_list_nth, poly_lie_deriv_eq, inv_fact_inv_factorial by lia.
  unfold taylor_hcoeffs. change (vscale (npow t k * ![k]) ((Nat.iter k (lie_deriv f) (poly_comp1 i)).[y0])) with (npow t k * ![k] * (Nat.iter k (lie_deriv f) (poly_comp1 i)).[y0]). ring.
Qed.

Variables (d : nat) (p : (@mpoly A (S d))^(S d)) (y : A^(S d)) (i : nat) (rho : Q).
Context `{rho_pos : !QPos rho}.
Hypothesis Hi : (i < S d)%nat.

Lemma taylor_value_error t (Ht : abs t <= rad d p y rho) N q : abs t * Rb d p y rho <= q -> (1 + 1) * q <= 1 ->
  abs ((sol d p y rho t) \_ i + y\_i - taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t) <= (1 + 1) * inject_Q rho * npow q (S N).
Proof.
  intros Hq Hq2. rewrite taylor_value_terms.
  pose proof (taylor_error d p y i rho Hi t Ht N q Hq Hq2) as T.
  change (abs (y\_i + (sol d p y rho t) \_ i - vsum (tterm (K_act := scalar_action) (taylor_hcoeffs d p y i) t) (S N)) <= (1 + 1) * inject_Q rho * npow q (S N)) in T.
  setoid_replace ((sol d p y rho t) \_ i + y\_i) with (y\_i + (sol d p y rho t) \_ i) by ring. exact T.
Qed.

Lemma taylor_value_increment t N : (1 + 1) * (abs t * Rb d p y rho) <= 1 ->
  abs (taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t - y\_i) <= (1 + 1) * inject_Q rho * (abs t * Rb d p y rho).
Proof.
  intros Hq. rewrite taylor_value_terms. exact (taylor_increment d p y i rho Hi t N Hq).
Qed.
End TaylorValue.
