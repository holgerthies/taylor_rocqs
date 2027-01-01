(*
   Bounds for the formal solution of an ODE, and the series of partial derivatives

   Definitions:
     derivatives f == the Hurwitz series of the partial derivatives of f at a point

   Main results:
     lie_deriv_l1_bounded, lie_deriv_iter_l1_bounded : bounds for the norm of (iterated)
         Lie derivatives
     taylor_coefficient_bound : the n-th Taylor coefficient is bounded by K (n M /
         rho)^n
     taylor_map_l1_bounded : the Taylor map is bounded with radius 4 rho / (27 M)
     derivatives_mul, derivatives_lie_deriv : f |-> derivatives f commutes with products
         and Lie derivatives
*)
From Stdlib Require Import Psatz QArith Qpower Qround ZArith List Arith Lia Permutation.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz formalsolution hurwitzcomp.
Require Import normedspace germ.
Import ListNotations.

(** * Bounds on the formal solution *)
Section FormalBound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Context {J : Type} `{IndexSet J}.
Context {A : Type} `{NormedAlgebra (CR := CR) A}.

Section Cauchy.

Lemma lie_deriv_at (F : H[J, A]^idx_dim) (q : H[J, A]) a :
  lie_deriv F q a == asum (fun i => hurwitz_mul (F\_i) (hurwitz_pdiff i q) a) (seq 0 idx_dim).
Proof.
  unfold lie_deriv, sum; generalize (seq 0 idx_dim); intros l.
  induction l as [|i l IH]; simpl; [reflexivity|rewrite <- IH; reflexivity].
Qed.

Lemma le_div_Q (X : R) (c K : Q) : (0 < c)%Q -> inject_Q c * X <= inject_Q K -> X <= inject_Q (K / c).
Proof.
  intros Hc HX.
  assert (Hc' : ~ (c == 0)%Q) by (intros E; rewrite E in Hc; apply (Qlt_irrefl 0); exact Hc).
  assert (Hi : 0 <= inject_Q (/ c)).
  { rewrite <- Q0; apply archimedean.Qle, Qlt_le_weak, Qinv_lt_0_compat, Hc. }
  assert (E : X == inject_Q (/ c) * (inject_Q c * X)).
  { setoid_replace (inject_Q (/ c) * (inject_Q c * X)) with ((inject_Q (/ c) * inject_Q c) * X)
      by ring.
    rewrite (injectQ_inv c Hc'); ring. }
  rewrite E at 1; unfold Qdiv; rewrite archimedean.Qmult, (mulC (inject_Q K)).
  exact (mul_le_compat_pos Hi HX).
Qed.

Lemma lie_deriv_l1_bounded (F : H[J, A]^idx_dim) q r r' M K :
  (0 <= r')%Q ->
  (r' < r)%Q ->
  (0 <= M)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) r' M) ->
  l1_bounded q r K ->
  l1_bounded (lie_deriv F q) r' (M * (K / (r - r'))).
Proof.
  intros Hr0 Hr1 HM HF Hq L HL.
  rewrite (weighted_sum_ext _ _ _ _ (lie_deriv_at F q)).
  set (L2 := right_support L).
  assert (HM' : 0 <= inject_Q M) by (rewrite <- Q0; apply archimedean.Qle, HM).
  eapply le_trans; [apply weighted_sum_asum_le, Hr0|].
  eapply le_trans.
  { apply lsum_le; intros i Hi; apply in_seq in Hi.
    eapply le_trans; [apply hurwitz_mul_weighted_sum; assumption|].
    apply (mul_le_le_compat_pos (weighted_sum_nonneg _ _ _ Hr0) (weighted_sum_nonneg _ _ _ Hr0)
             (HF i ltac:(lia) _ (NoDup_nodup _ _)) (le_refl _)). }
  rewrite <- lsum_mul_l, archimedean.Qmult; apply mul_le_compat_pos; [exact HM'|].
  apply le_div_Q; [lra|].
  eapply le_trans; [apply (hurwitz_cauchy_estimate q r r' (fun _ => L2)); [exact Hr0|lra|intros; apply NoDup_nodup]|].
  apply Hq, NoDup_nodup.
Qed.

Lemma lie_deriv_iter_l1_bounded (F : H[J, A]^idx_dim) q rho h M K k :
  (0 < h)%Q ->
  (0 <= M)%Q ->
  (inject_Z (Z.of_nat k) * h <= rho)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) rho M) ->
  l1_bounded q rho K ->
  l1_bounded (Nat.iter k (lie_deriv F) q) (rho - inject_Z (Z.of_nat k) * h) (K * (M / h) ^ Z.of_nat k).
Proof.
  intros Hh HM Hk HF Hq; induction k as [|k IH].
  - simpl Nat.iter; change (inject_Z (Z.of_nat 0)) with 0%Q in *;
      change (Z.of_nat 0) with 0%Z; simpl Qpower.
    eapply l1_bounded_bound_le; [|eapply l1_bounded_radius_le; [| |exact Hq]]; lra.
  - rewrite inject_Z_S in Hk.
    assert (Hk0 : (0 <= inject_Z (Z.of_nat k))%Q) by (unfold QArith_base.Qle; simpl; lia).
    assert (Hkh : (0 <= inject_Z (Z.of_nat k) * h)%Q) by (apply Qmult_le_0_compat; lra).
    assert (Hr : (rho - inject_Z (Z.of_nat (S k)) * h == rho - inject_Z (Z.of_nat k) * h - h)%Q)
      by (rewrite inject_Z_S; ring).
    simpl Nat.iter.
    eapply l1_bounded_bound_le; [|apply (lie_deriv_l1_bounded F _ (rho - inject_Z (Z.of_nat k) * h));
      [| |exact HM| |apply IH; lra]].
    + rewrite Hr, Qpow_S; apply Qle_lteq; right.
      assert (Ed : QArith_base.Qeq (rho - inject_Z (Z.of_nat k) * h
                                    - (rho - inject_Z (Z.of_nat k) * h - h)) h) by ring.
      rewrite Ed; field; intros E; rewrite E in Hh; apply (Qlt_irrefl 0); exact Hh.
    + rewrite Hr; lra.
    + rewrite Hr; lra.
    + intros i Hi; eapply l1_bounded_radius_le; [| |apply HF, Hi]; rewrite Hr; lra.
Qed.

Theorem taylor_coefficient_bound (F : H[J, A]^idx_dim) q rho M K n :
  (0 < rho)%Q ->
  (0 <= M)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) rho M) ->
  l1_bounded q rho K ->
  `|Nat.iter n (lie_deriv F) q idx0| <= inject_Q (K * (inject_Z (Z.of_nat n) * M / rho) ^ Z.of_nat n).
Proof.
  intros Hrho HM HF Hq; apply l1_bounded_head.
  destruct n as [|n].
  - eapply l1_bounded_bound_le; [|eapply l1_bounded_radius_le; [| |exact Hq]]; simpl; lra.
  - set (m := inject_Z (Z.of_nat (S n))).
    assert (Hm : (0 < m)%Q) by (unfold m, Qlt; simpl; lia).
    assert (Hh : (0 < rho / m)%Q) by (apply Qlt_shift_div_l; lra).
    assert (E : (m * (rho / m) == rho)%Q) by (field; lra).
    pose proof (lie_deriv_iter_l1_bounded F q rho (rho / m) M K (S n) Hh HM
                  (proj2 (Qle_lteq _ _) (or_intror E)) HF Hq) as Hb.
    eapply l1_bounded_radius_le in Hb; [|apply Qle_refl|fold m; lra].
    eapply l1_bounded_bound_le; [|exact Hb].
    apply Qle_lteq; right; fold m; apply Qmult_comp; [reflexivity|].
    apply Qpower_comp; [|reflexivity]; field; lra.
Qed.
End Cauchy.

End FormalBound.

Lemma pow_succ_sub_le m k : (k <= m)%nat -> ((m + 1) ^ k * (m - k) <= m ^ (k + 1))%nat.
Proof.
  induction k as [|k IH]; intros Hk; [simpl; lia|].
  specialize (IH ltac:(lia)).
  replace (S k + 1)%nat with (S (k + 1)) by lia.
  rewrite Nat.pow_succ_r', Nat.pow_succ_r'.
  assert (A : ((m + 1) * (m - S k) <= m * (m - k))%nat) by nia.
  nia.
Qed.

Lemma succ_pow_le n : (8 * (n + 1) ^ n <= 27 * n ^ n)%nat.
Proof.
  destruct n as [|n]; [simpl; lia|].
  set (m := S n); assert (Hm : (0 < m)%nat) by lia; clearbody m.
  pose proof (pow_succ_sub_le (3 * m) m ltac:(lia)) as H1.
  replace (3 * m - m)%nat with (2 * m)%nat in H1 by lia.
  rewrite Nat.pow_add_r, Nat.pow_1_r in H1.
  assert (H3 : (((3 * m + 3) * (3 * m) * (3 * m)) ^ m <= ((3 * m + 1) * (3 * m + 1) * (3 * m + 1)) ^ m)%nat)
    by (apply Nat.pow_le_mono_l; nia).
  rewrite !Nat.pow_mul_l in H3.
  set (a := ((3 * m + 1) ^ m)%nat) in *; set (b := ((3 * m) ^ m)%nat) in *.
  assert (H2 : (2 * a <= 3 * b)%nat) by nia.
  assert (E : ((3 * m + 3) ^ m = 3 ^ m * (m + 1) ^ m)%nat)
    by (rewrite <- Nat.pow_mul_l; f_equal; lia).
  assert (Eb : (b = 3 ^ m * m ^ m)%nat) by (unfold b; apply Nat.pow_mul_l).
  assert (Hb : (0 < b)%nat) by (unfold b; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (H4 : (2 * a * (2 * a) * (2 * a) <= 3 * b * (3 * b) * (3 * b))%nat)
    by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono|]; exact H2).
  assert (H5 : (8 * (3 * m + 3) ^ m * (b * b) <= 27 * b * (b * b))%nat) by nia.
  apply Nat.mul_le_mono_pos_r in H5; [|nia].
  rewrite E, Eb in H5.
  assert (H3m : (0 < 3 ^ m)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  apply (Nat.mul_le_mono_pos_l _ _ (3 ^ m)); [exact H3m|]; nia.
Qed.

Lemma pow_le_fact n : (n ^ n * 8 ^ n <= 27 ^ n * fact n)%nat.
Proof.
  induction n as [|n IH]; [simpl; lia|].
  pose proof (Nat.mul_le_mono_r _ _ (8 ^ n) (succ_pow_le n)) as H.
  apply (Nat.mul_le_mono_l _ _ 27) in IH.
  rewrite Nat.add_1_r in H; rewrite !Nat.pow_succ_r'; simpl fact.
  assert (H2 : (S n ^ n * 8 ^ n * 8 <= 27 ^ n * fact n * 27)%nat) by nia.
  apply (Nat.mul_le_mono_l _ _ (S n)) in H2; nia.
Qed.

Lemma pow_fact_Q (q : Q) n : (0 <= q)%Q ->
  ((inject_Z (Z.of_nat n) * q) ^ Z.of_nat n
   <= inject_Z (Z.of_nat (fact n)) * ((Qmake 27 8) * q) ^ Z.of_nat n)%Q.
Proof.
  intros Hq; rewrite !Qmult_power, Qpow_inject_nat, Qmult_assoc.
  apply Qmult_le_compat_r; [|apply Qpow_nonneg, Hq].
  assert (E : ((Qmake 27 8) ^ Z.of_nat n == inject_Z (Z.of_nat (27 ^ n)) / inject_Z (Z.of_nat (8 ^ n)))%Q).
  { unfold Qdiv; rewrite <- !Qpow_inject_nat, <- Qinv_power, <- Qmult_power; apply Qpower_comp; reflexivity. }
  rewrite E; unfold Qdiv; rewrite Qmult_assoc; apply Qle_shift_div_l.
  - change 0%Q with (inject_Z 0); rewrite <- Zlt_Qlt; pose proof (Nat.pow_nonzero 8 n); lia.
  - rewrite <- !inject_Z_mult, <- Zle_Qle, <- !Nat2Z.inj_mul; pose proof (pow_le_fact n); lia.
Qed.

Section TimeGerm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring TRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma half_pow_sum s N :
  (fold_right (fun n acc => (Qmake 1 2) ^ Z.of_nat n + acc)%Q 0%Q (seq s N)
   == 2 * (Qmake 1 2) ^ Z.of_nat s - 2 * (Qmake 1 2) ^ Z.of_nat (s + N))%Q.
Proof.
  revert s; induction N as [|N IH]; intros s; simpl.
  - rewrite Nat.add_0_r; ring.
  - rewrite IH, (Qpow_S _ s); replace (S s + N)%nat with (s + S N)%nat by lia; ring.
Qed.

Lemma half_pow_list (L : list nat) : NoDup L ->
  lsum (fun n => inject_Q ((Qmake 1 2) ^ Z.of_nat n)) L <= (inject_Q 2 : R).
Proof.
  intros HL.
  set (N := S (list_max L)).
  assert (Hi : incl L (seq 0 N)).
  { intros n Hn; apply in_seq; split; [lia|].
    unfold N; pose proof (proj1 (list_max_le L (list_max L)) (le_n _)) as Hm.
    rewrite Forall_forall in Hm; specialize (Hm n Hn); lia. }
  eapply le_trans; [apply (lsum_incl Nat.eq_dec); [|exact HL|exact Hi]|].
  - intros n; rewrite <- Q0; apply archimedean.Qle, Qpow_nonneg; unfold QArith_base.Qle; simpl; lia.
  - rewrite lsum_inject_Q; apply archimedean.Qle; rewrite half_pow_sum.
    pose proof (Qpow_nonneg (Qmake 1 2) (0 + N) ltac:(unfold QArith_base.Qle; simpl; lia)).
    change ((Qmake 1 2)^Z.of_nat 0)%Q with 1%Q; lra.
Qed.

Context {J : Type} `{IndexSet J}.
Context {A : Type} `{NormedAlgebra (CR := CR) A}.

Theorem taylor_map_l1_bounded (F : H[J, A]^idx_dim) q rho M K :
  (0 < rho)%Q ->
  (0 < M)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) rho M) ->
  l1_bounded q rho K ->
  l1_bounded (fun n : nat => Nat.iter n (lie_deriv F) q idx0) (4 * rho / (27 * M)) (2 * K).
Proof.
  intros Hrho HM HF Hq L HL.
  assert (HK : (0 <= K)%Q).
  { destruct (Qlt_le_dec K 0) as [Hn|Hp]; [|exact Hp].
    exfalso; pose proof (Hq [] (NoDup_nil _)) as H0'; simpl in H0'.
    apply H0'; eapply CRlt_le_trans; [apply CR_of_Q_lt, Hn|]; apply CRle_refl. }
  assert (Hs : (0 <= 4 * rho / (27 * M))%Q) by (apply Qle_shift_div_l; lra).
  rewrite weighted_sum_terms.
  apply (le_trans _ (lsum (fun n => inject_Q K * inject_Q ((Qmake 1 2) ^ Z.of_nat n)) L)).
  2: { rewrite <- lsum_mul_l, (archimedean.Qmult 2 K), mulC.
       rewrite (mulC _ (inject_Q K)), (mulC (inject_Q 2)).
       apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle, HK|apply half_pow_list, HL]. }
  apply lsum_le; intros n _; unfold weight_term.
  pose proof (taylor_coefficient_bound F q rho M K n Hrho ltac:(lra) HF Hq) as Hb.
  assert (Hw : 0 <= inject_Q (hurwitz_weight (4 * rho / (27 * M)) n))
    by (rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hs).
  eapply le_trans; [rewrite (mulC (norm _)); exact (mul_le_compat_pos Hw Hb)|].
  rewrite <- !archimedean.Qmult; apply archimedean.Qle.
  unfold hurwitz_weight; rewrite nat_degree, nat_fact.
  assert (Hf : (0 < inject_Z (Z.of_nat (fact n)))%Q)
    by (pose proof (lt_O_fact n); unfold Qlt; simpl; lia).
  assert (Hm : (0 <= M / rho)%Q) by (apply Qle_shift_div_l; lra).
  pose proof (pow_fact_Q (M / rho) n Hm) as P.
  assert (E1 : ((inject_Z (Z.of_nat n) * M / rho) ^ Z.of_nat n == (inject_Z (Z.of_nat n) * (M / rho)) ^ Z.of_nat n)%Q)
    by (apply Qpower_comp; [field; lra|reflexivity]).
  assert (E2 : ((Qmake 27 8 * (M / rho)) ^ Z.of_nat n * (4 * rho / (27 * M)) ^ Z.of_nat n == (Qmake 1 2) ^ Z.of_nat n)%Q)
    by (rewrite <- Qmult_power; apply Qpower_comp; [field; split; lra|reflexivity]).
  set (w := ((4 * rho / (27 * M)) ^ Z.of_nat n)%Q) in *.
  assert (Hw' : (0 <= w)%Q) by (apply Qpow_nonneg, Hs).
  rewrite E1.
  set (a := ((inject_Z (Z.of_nat n) * (M / rho)) ^ Z.of_nat n)%Q) in *.
  set (b := ((Qmake 27 8 * (M / rho)) ^ Z.of_nat n)%Q) in *.
  set (f := inject_Z (Z.of_nat (fact n))) in *.
  assert (Wf : (0 <= w / f)%Q) by (apply Qle_shift_div_l; [exact Hf|rewrite Qmult_0_l; exact Hw']).
  apply (Qle_trans _ (w / f * (K * (f * b)))).
  - rewrite !(Qmult_comm (w / f)), !(Qmult_comm K). apply Qmult_le_compat_r; [apply Qmult_le_compat_r; [exact P|exact HK]|exact Wf].
  - apply Qle_lteq; right. rewrite <- E2. field. intro Z; rewrite Z in Hf; discriminate.
Qed.
End TimeGerm.

(** * The series of partial derivatives *)

#[global] Instance derive_helper_proper_full `{PartialDifferentialRing} {d} i :
  Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (derive_rec_helper (d := d) i).
Proof.
  intros a b eq k1 k2 eq'. revert i. induction d; intros; simpl; [rewrite eq; reflexivity|].
  destruct (destruct_tuple_cons k1) as [hd [tl ->]]. destruct (destruct_tuple_cons k2) as [hd' [tl' ->]].
  apply tuple_cons_equiv in eq'. destruct eq'.
  enough (hd = hd') as -> by (apply nth_derivative_proper; setoid_rewrite IHd; try reflexivity; auto).
  simpl in H1; auto.
Defined.

Lemma deriv_rec_next_pdiff `{PartialDifferentialRing} {m} f (k : nat^m) i : (i < m)%nat ->
  derive_rec (pdiff i f) k == derive_rec f (k + nth1 m i).
Proof.
  intros. unfold derive_rec. rewrite deriv_next_helper.
  enough (forall j, D[i + j] (derive_rec_helper j f k) == derive_rec_helper j f (k + nth1 m i)).
  { replace i with (i + 0)%nat at 1 by lia. apply H2. }
  generalize dependent i; induction m; intros; try lia.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  destruct i.
  - replace (0 + j)%nat with j by lia. simpl nth1. setoid_rewrite tuple_cons_plus.
    replace (k0 + 1)%nat with (S k0) by lia. rewrite add0, !derive_rec_helper_next.
    rewrite nth_derivative_S, nth_deriv_independent. reflexivity.
  - simpl nth1. setoid_rewrite tuple_cons_plus. replace (k0 + 0)%nat with k0 by lia.
    rewrite !derive_rec_helper_next, <-nth_deriv_independent. apply nth_derivative_proper.
    replace (S i + j)%nat with (i + S j)%nat by lia. apply IHm; lia.
Qed.

Fixpoint to_tuple (d : nat) : multi_index d -> nat^d :=
  match d return multi_index d -> nat^d with
  | O => fun _ => 0
  | S d' => fun a => tuple_cons (fst a) (to_tuple d' (snd a))
  end.

Lemma to_tuple_add_unit d i (a : multi_index d) : (i < d)%nat ->
  to_tuple d (idx_add a (idx_unit i)) == to_tuple d a + nth1 d i.
Proof.
  change (idx_add a (idx_unit i)) with (mi_add d a (mi_unit d i)).
  revert i a; induction d as [|d IH]; intros i a Hi; [lia|].
  rewrite mi_add_unit; destruct a as [n b], i as [|i]; cbn [fst snd].
  - change (to_tuple (S d) (n, b) + nth1 (S d) 0) with (tuple_cons n (to_tuple d b) + tuple_cons 1 0).
    rewrite tuple_cons_plus, add0, Nat.add_1_r; reflexivity.
  - change (to_tuple (S d) (n, b) + nth1 (S d) (S i))
      with (tuple_cons n (to_tuple d b) + tuple_cons 0 (nth1 d i)).
    change (to_tuple (S d) (n, mi_add d b (mi_unit d i)))
      with (tuple_cons n (to_tuple d (mi_add d b (mi_unit d i)))).
    rewrite tuple_cons_plus, (IH i b), Nat.add_0_r by lia; reflexivity.
Qed.

Section Derivatives.
Context {P : Type} `{P_pdiff : PartialDifferentialRing (A := P)}.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Context (ev : P -> K) `{ev_hom : !SemiRingHom ev} (d : nat).

Definition derivatives (f : P) : H[multi_index d, K] := fun a => ev (Dx[to_tuple d a] f).

#[global] Instance derivatives_proper : Proper (equiv ==> equiv) derivatives.
Proof. intros f g E a; unfold derivatives; apply hom_proper; rewrite E; reflexivity. Qed.

Lemma derivatives_add f g : derivatives (f + g) == derivatives f + derivatives g.
Proof. intros a; unfold derivatives; simpl; rewrite derive_rec_plus; apply hom_add. Qed.

Lemma nth_derivative_zero i k : nth_derivative i (0 : P) k == 0.
Proof. induction k as [|k IH]; simpl; [reflexivity|]. rewrite IH. apply (derivation_zero (pdiff i)). Qed.

Lemma derivatives_zero : derivatives 0 == 0.
Proof.
  intros a; unfold derivatives, derive_rec. transitivity (ev 0); [|apply hom_zero].
  apply hom_proper; generalize 0%nat; induction d as [|e IH]; intros i; [reflexivity|].
  destruct a as [n b]. change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
  rewrite derive_rec_helper_next, (nth_derivative_proper i n _ _ (IH b (S i))). apply nth_derivative_zero.
Qed.

Lemma derivatives_idx0 f : derivatives f idx0 == ev f.
Proof.
  unfold derivatives, derive_rec; apply hom_proper; generalize 0%nat.
  induction d as [|e IH]; intros i; [reflexivity|].
  change (to_tuple (S e) idx0) with (tuple_cons 0%nat (to_tuple e idx0)).
  rewrite derive_rec_helper_next; apply IH.
Qed.

Lemma derivatives_pdiff i f : (i < d)%nat -> derivatives (pdiff i f) == hurwitz_pdiff i (derivatives f).
Proof.
  intros Hi a; unfold derivatives, hurwitz_pdiff.
  replace (Nat.ltb i idx_dim) with true by (symmetry; apply Nat.ltb_lt; exact Hi).
  rewrite deriv_rec_next_pdiff, to_tuple_add_unit by exact Hi; reflexivity.
Qed.

Lemma derivatives_mul f g : derivatives (f * g) == derivatives f * derivatives g.
Proof.
  intros a; remember (degree a) as n eqn:En; revert f g a En.
  induction n as [|n IH]; intros f g a En.
  - rewrite (mi_degree0_eq d a) by auto; simpl; unfold hurwitz_mul.
    rewrite wsum_splits; cbn [to_mi multi_index_IndexSet]; rewrite mi_wsum0.
    change (mi0 d) with (idx0 (J := multi_index d)); rewrite !derivatives_idx0; apply hom_mul.
  - change (degree a) with (mi_degree d a) in En.
    destruct (mi_pred d a) as [i [b [Hi ->]]]; [lia|].
    change (mi_add d b (mi_unit d i)) with (idx_add (J := multi_index d) b (idx_unit i)) in *.
    assert (En2 : S n = degree (J := multi_index d) (idx_add b (idx_unit i))) by exact En.
    clear En; rewrite degree_add_unit in En2 by exact Hi; injection En2 as En.
    assert (E : forall h, h (idx_add b (idx_unit i)) == hurwitz_pdiff i h b).
    { intros h; unfold hurwitz_pdiff.
      replace (Nat.ltb i idx_dim) with true by (symmetry; apply Nat.ltb_lt; exact Hi); reflexivity. }
    etransitivity; [apply E|]; etransitivity; [|symmetry; apply E].
    rewrite <- (derivatives_pdiff i _ Hi b).
    pose proof (pdiff_mult (A := H[multi_index d, K]) i (derivatives f) (derivatives g) b) as M.
    pose proof (derivatives_proper _ _ (pdiff_mult i f g) b) as N.
    pose proof (derivatives_add (g * D[i] f) (f * D[i] g) b) as A.
    simpl in M, A; rewrite M, N, A, (IH g _ b En), (IH f _ b En).
    pose proof (derivatives_pdiff i f Hi) as Df; pose proof (derivatives_pdiff i g Hi) as Dg.
    simpl; unfold hurwitz_mul; apply add_proper; apply wsum_ext; intros;
      [rewrite (Df _)|rewrite (Dg _)]; reflexivity.
Qed.

Lemma derivatives_sum (f : nat -> P) n : derivatives (sum f n) == sum (fun i => derivatives (f i)) n.
Proof.
  unfold sum; generalize (seq 0 n); intros l; induction l as [|i l IH]; [apply derivatives_zero|].
  cbn [map fold_right]; rewrite derivatives_add, IH; reflexivity.
Qed.

Lemma derivatives_lie_deriv (F : P^d) p :
  derivatives (lie_deriv F p) == lie_deriv (tuple_map derivatives F) (derivatives p).
Proof.
  unfold lie_deriv; rewrite derivatives_sum; apply sum_ext; intros i Hi.
  rewrite derivatives_mul, derivatives_pdiff by exact Hi.
  rewrite (tuple_map_nth derivatives F i 0 0) by exact Hi; reflexivity.
Qed.

Lemma derivatives_iter (F : P^d) p n :
  derivatives (Nat.iter n (lie_deriv F) p)
  == Nat.iter n (lie_deriv (tuple_map derivatives F)) (derivatives p).
Proof.
  induction n as [|n IH]; [reflexivity|]; simpl Nat.iter.
  rewrite derivatives_lie_deriv; unfold lie_deriv at 1 2; apply sum_ext; intros i _.
  rewrite IH; reflexivity.
Qed.
Lemma hurwitz_eq_pdiff (f g : H[multi_index d, K]) :
  f idx0 == g idx0 -> (forall i, (i < d)%nat -> hurwitz_pdiff i f == hurwitz_pdiff i g) -> f == g.
Proof.
  intros E0 Hd a. destruct (Nat.eq_dec (mi_degree d a) 0) as [Z|Nz].
  - rewrite (mi_degree0_eq d a Z). exact E0.
  - destruct (mi_pred d a Nz) as [i [b [Hi ->]]].
    pose proof (Hd i Hi b) as E. unfold hurwitz_pdiff in E.
    replace (Nat.ltb i idx_dim) with true in E by (symmetry; apply Nat.ltb_lt; exact Hi). exact E.
Qed.

Lemma derivatives_one : derivatives 1 == 1.
Proof.
  apply hurwitz_eq_pdiff.
  - rewrite derivatives_idx0, hom_one. simpl. destruct (idx_eq_dec _ _) as [_|C]; [reflexivity|contradiction C; reflexivity].
  - intros i Hi. rewrite <- derivatives_pdiff by exact Hi. rewrite pdiff_one, derivatives_zero.
    symmetry. exact (pdiff_one (A := H[multi_index d, K]) i).
Qed.
End Derivatives.
