(* The step of the solver from derivative polynomials computed once in advance.
   taylor_shift: the Taylor polynomial from the derivative polynomials of p (polyivp.v),
   evaluated at y, is y_i plus the partial sum of the solution germ of p shifted to y
   (odederivative.v).  taylor_error: its distance to the step value, and taylor_increment:
   its distance to y_i. *)
From Stdlib Require Import Psatz List Ring ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers tuple polynomial combinatorics liederiv polyivp psderivative germeval odederivative formalsolution.
Open Scope algebra_scope.

Section TaylorStep.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A :=A)).

Lemma eval_poly_sum (p : @poly A) (x : A) : eval_poly p x == sum (fun i => (nth i p 0) * npow x i) (length p).
Proof.
  induction p; [reflexivity|].
  simpl. rewrite sum_S_fun, IHp.
  apply ring_eq_plus_eq; [simpl; ring|].
  rewrite sum_mult. apply sum_ext. intros. simpl. ring.
Qed.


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

Lemma eval_tuple_rec_nth {n m} (ps : (@mpoly A m)^n) xs i : (i < n)%nat -> (eval_tuple_rec ps xs)\_i == (ps\_i).[xs].
Proof.
  revert i. induction n; intros i Hi; [lia|].
  destruct (destruct_tuple_cons ps) as [p0 [ps' ->]].
  rewrite eval_tuple_rec_cons.
  destruct i.
  - rewrite !tuple_nth_cons_hd. reflexivity.
  - rewrite !tuple_nth_cons_tl. apply IHn. lia.
Qed.

(* the Taylor polynomial from the derivative polynomials of f, evaluated at y0, is y0_i plus
   the partial sum of the solution germ of f shifted to y0 *)
Lemma taylor_shift {d} (f : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) n i t : (i < S d)%nat ->
  taylor_value (taylor_list (poly_lie_deriv f) (poly_comp1 i) n) y0 t == ps_sum (coeff d f y0 i) t (S n) + y0\_i.
Proof.
  intros Hi.
  assert (Ec : forall k, (k < S n)%nat -> nth k (taylor_coeffs (taylor_list (poly_lie_deriv f) (poly_comp1 i) n) y0) 0 == ![k] * (Nat.iter k (lie_deriv f) (poly_comp1 i)).[y0]).
  { intros k Hk. rewrite taylor_coeffs_nth by (rewrite taylor_list_length; auto).
    rewrite rev_nth by (rewrite taylor_list_length; auto). rewrite taylor_list_length.
    replace (S n - S k)%nat with (n - k)%nat by lia.
    rewrite taylor_list_nth, poly_lie_deriv_eq, inv_fact_inv_factorial by lia. reflexivity. }
  unfold coeff, gcoeff, fs, shift_mpoly. destruct (seq_to_tuple _ _) as [tau Htau].
  assert (Htau' : forall j, (j < S d)%nat -> tau\_j == poly_comp1 j + const_to_mpoly (S d) y0\_j)
    by (intros; rewrite Htau; auto; reflexivity).
  assert (Ey : eval_tuple_rec tau 0 == y0).
  { apply (tuple_nth_ext' _ _ 0 0); intros j Hj.
    rewrite eval_tuple_rec_nth, Htau' by auto.
    rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval, vec0_nth. ring. }
  unfold taylor_value, ps_sum. rewrite eval_poly_sum, taylor_coeffs_length, taylor_list_length, !sum_S_fun.
  rewrite (Ec 0%nat) by lia. simpl Nat.iter. rewrite !poly_comp1_eval, vec0_nth.
  enough (sum (fun k => nth (S k) (taylor_coeffs (taylor_list (poly_lie_deriv f) (poly_comp1 i) n) y0) 0 * npow t (S k)) n ==
          sum (fun k => ![S k] * (Nat.iter (S k) (lie_deriv (tuple_map (fun q => mpoly_composition q tau) f)) (poly_comp1 i)).[0] * npow t (S k)) n) as -> by (simpl; ring).
  apply sum_ext; intros k Hk.
  rewrite (Ec (S k)) by lia.
  rewrite (iter_shift y0 tau Htau' f i k Hi), mpoly_composition_spec, Ey. reflexivity.
Qed.

Section Error.
Variables (d : nat) (p : (@mpoly A (S d))^(S d)) (y : A^(S d)) (i : nat) (k : nat).
Hypothesis Hi : (i < S d)%nat.

(* the step value and the Taylor polynomial of order N differ by at most 2^k 2 q^(N+1)
   for q >= |t| Rb, 2 q <= 1 *)
Lemma taylor_error t (Ht : abs t <= rad d p y k) N q : abs t * Rb d p y k <= q -> (1 + 1) * q <= 1 ->
  abs ((sol_value d p y k t Ht) \_ i + y\_i - taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t) <= (1 + 1) * Kb k * npow q (S N).
Proof.
  intros Hq Hq2. rewrite taylor_shift by exact Hi.
  setoid_replace ((sol_value d p y k t Ht) \_ i + y\_i - (ps_sum (coeff d p y i) t (S N) + y\_i))
    with ((sol_value d p y k t Ht) \_ i - ps_sum (coeff d p y i) t (S N)) by ring.
  apply solution_tail_nth; auto.
  - apply (le_trans _ (abs t * Rb d p y k)); [apply mul_pos_pos; [apply abs_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y k) (Rc_le_Rb d p y k))]|exact Hq].
  - apply (le_trans _ _ _ (mul_le_compat_pos (abs_nonneg t) (Rc_le_Rb d p y k)) Hq).
Qed.

(* the Taylor polynomial differs from y_i by at most 2^k 2 |t| Rb for 2 |t| Rb <= 1 *)
Lemma taylor_increment t N : (1 + 1) * (abs t * Rb d p y k) <= 1 ->
  abs (taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t - y\_i) <= (1 + 1) * Kb k * (abs t * Rb d p y k).
Proof.
  intros Hq. rewrite taylor_shift by exact Hi.
  set (q := abs t * Rb d p y k) in *.
  assert (q0 : 0 <= q) by (apply mul_pos_pos; [apply abs_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y k) (Rc_le_Rb d p y k))]).
  assert (K0 : 0 <= Kb k) by (apply npow_pos, two_nonneg).
  assert (Tm : forall m, abs (coeff d p y i m * npow t m) <= Kb k * npow q m).
  { intros m. rewrite abs_mult, abs_of_npow.
    apply (le_trans _ (Kb k * npow (Rc d p y k) m * npow (abs t) m)).
    { apply mul_le_le_compat_pos; [apply abs_nonneg|apply npow_pos, abs_nonneg|apply coeff_bound|apply le_refl]. }
    rewrite mulA, <- npow_mult. apply mul_le_compat_pos; [exact K0|].
    apply npow_monotone; [apply mul_pos_pos; [apply Rc_nonneg|apply abs_nonneg]|].
    rewrite mulC. apply mul_le_compat_pos; [apply abs_nonneg|apply Rc_le_Rb]. }
  (* |sum_(1 <= m < n) c_m t^m| <= 2 Kb q - 2 Kb q^n *)
  assert (C : forall n, abs (ps_sum (coeff d p y i) t (S n) - coeff d p y i 0%nat) <= (1 + 1) * Kb k * q - (1 + 1) * Kb k * npow q (S n)).
  { induction n.
    - unfold ps_sum. rewrite sum_S_fun. cbn [sum seq map fold_right npow].
      setoid_replace (coeff d p y i 0%nat * 1 + 0 - coeff d p y i 0%nat) with (0 : A) by ring.
      setoid_replace ((1 + 1) * Kb k * q - (1 + 1) * Kb k * (q * 1)) with (0 : A) by ring.
      rewrite (proj2 (abs_zero 0)) by reflexivity. apply le_refl.
    - unfold ps_sum at 1. rewrite sum_S. fold (ps_sum (coeff d p y i) t (S n)).
      setoid_replace (ps_sum (coeff d p y i) t (S n) + coeff d p y i (S n) * npow t (S n) - coeff d p y i 0%nat)
        with ((ps_sum (coeff d p y i) t (S n) - coeff d p y i 0%nat) + coeff d p y i (S n) * npow t (S n)) by ring.
      apply (le_trans _ _ _ (abs_triangle _ _)).
      apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ IHn (Tm (S n)))).
      apply le_iff_le0. change (npow q (S (S n))) with (q * npow q (S n)).
      setoid_replace ((1 + 1) * Kb k * q - (1 + 1) * Kb k * (q * npow q (S n)) - ((1 + 1) * Kb k * q - (1 + 1) * Kb k * npow q (S n) + Kb k * npow q (S n)))
        with (Kb k * npow q (S n) * (1 - (1 + 1) * q)) by ring.
      apply mul_pos_pos; [apply mul_pos_pos; [exact K0|apply npow_pos, q0]|].
      apply le_iff_le0 in Hq. exact Hq. }
  assert (Z0 : coeff d p y i 0%nat == 0).
  { unfold coeff, gcoeff. simpl Nat.iter. rewrite poly_comp1_eval, vec0_nth. ring. }
  setoid_replace (ps_sum (coeff d p y i) t (S N) + y\_i - y\_i) with (ps_sum (coeff d p y i) t (S N) - coeff d p y i 0%nat) by (rewrite Z0; ring).
  apply (le_trans _ _ _ (C N)). apply le_iff_le0.
  setoid_replace ((1 + 1) * Kb k * q - ((1 + 1) * Kb k * q - (1 + 1) * Kb k * npow q (S N))) with ((1 + 1) * Kb k * npow q (S N)) by ring.
  apply mul_pos_pos; [apply mul_pos_pos; [|exact K0]|apply npow_pos, q0].
  apply (le_trans _ 1); [apply le_0_1|]. setoid_replace (1 : A) with (1 + 0) at 1 by ring. apply le_le_plus_le; [apply le_refl|apply le_0_1].
Qed.
End Error.
End TaylorStep.
