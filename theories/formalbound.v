(* Bounds on the formal solution of an ODE in the weighted l1 norm: the Lie derivative,
   its iterates and the Taylor coefficients, and the solution as a germ. *)
From Stdlib Require Import ZArith QArith Qpower Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple indexset hurwitz normedspace normedalgebra qpower listsum germ formalsolution liederiv.
Import ListNotations.

Section FormalBound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.


Context {J : Type} `{IndexSet J}.
Context {A : Type} `{NormedAlgebra (CR := CR) A}.


Section Cauchy.


(* the coefficients of D q = sum_i F_i d_i q  (lie_deriv, formalsolution.v) *)
Lemma lie_deriv_at (F : H[J, A]^idx_dim) (q : H[J, A]) a :
  lie_deriv F q a == asum (fun i => hurwitz_mul (F\_i) (hurwitz_pdiff i q) a) (seq 0 idx_dim).
Proof.
  unfold lie_deriv, sum; generalize (seq 0 idx_dim); intros l.
  induction l as [|i l IH]; simpl; [reflexivity|rewrite <- IH; reflexivity].
Qed.


(* from (r - r') X <= K follows X <= K / (r - r') *)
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

(* ||D q||_r' <= M ||q||_r / (r - r')  when ||F_i||_r' <= M *)
Theorem lie_deriv_l1_bounded (F : H[J, A]^idx_dim) q r r' M K :
  (0 <= r')%Q -> (r' < r)%Q -> (0 <= M)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) r' M) -> l1_bounded q r K ->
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


(* k steps of size h from radius rho:  ||D_F^k q||_(rho - k h) <= K (M / h)^k *)
Lemma lie_deriv_iter_l1_bounded (F : H[J, A]^idx_dim) q rho h M K k :
  (0 < h)%Q -> (0 <= M)%Q -> (inject_Z (Z.of_nat k) * h <= rho)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) rho M) -> l1_bounded q rho K ->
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

(* the n-th Taylor coefficient  (D_F^n q)(0)  is bounded by K (n M / rho)^n *)
Theorem taylor_coefficient_bound (F : H[J, A]^idx_dim) q rho M K n :
  (0 < rho)%Q -> (0 <= M)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) rho M) -> l1_bounded q rho K ->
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

(* n^n <= 4^n n!, from (2n+1)^n <= 2 (2n)^n *)
Lemma pow_succ_sub_le m k : (k <= m)%nat -> ((m + 1) ^ k * (m - k) <= m ^ (k + 1))%nat.
Proof.
  induction k as [|k IH]; intros Hk; [simpl; lia|].
  specialize (IH ltac:(lia)).
  replace (S k + 1)%nat with (S (k + 1)) by lia.
  rewrite Nat.pow_succ_r', Nat.pow_succ_r'.
  assert (A : ((m + 1) * (m - S k) <= m * (m - k))%nat) by nia.
  nia.
Qed.

Lemma succ_pow_le n : ((n + 1) ^ n <= 4 * n ^ n)%nat.
Proof.
  destruct n as [|n]; [simpl; lia|].
  set (m := S n); assert (Hm : (0 < m)%nat) by lia; clearbody m.
  pose proof (pow_succ_sub_le (2 * m) m ltac:(lia)) as H1.
  replace (2 * m - m)%nat with m in H1 by lia.
  rewrite Nat.pow_add_r, Nat.pow_1_r in H1.
  set (a := ((2 * m + 1) ^ m)%nat) in *; set (b := ((2 * m) ^ m)%nat) in *.
  assert (H2 : (a <= 2 * b)%nat) by nia.
  assert (H3 : ((4 * m * (m + 1)) ^ m <= a * a)%nat).
  { unfold a; rewrite <- Nat.pow_mul_l; apply Nat.pow_le_mono_l; nia. }
  assert (Eb : (b = 2 ^ m * m ^ m)%nat) by (unfold b; apply Nat.pow_mul_l).
  rewrite !Nat.pow_mul_l in H3.
  assert (E4 : (4 ^ m = 2 ^ m * 2 ^ m)%nat) by (rewrite <- Nat.pow_mul_l; reflexivity).
  assert (Hp : (0 < 4 ^ m * m ^ m)%nat)
    by (apply Nat.mul_pos_pos; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  apply (Nat.mul_le_mono_pos_l _ _ (4 ^ m * m ^ m)); [exact Hp|].
  assert (Ha2 : (a * a <= 4 * (b * b))%nat) by nia.
  assert (Eb2 : (b * b = 4 ^ m * m ^ m * m ^ m)%nat) by (rewrite Eb, E4; ring).
  nia.
Qed.

Lemma pow_le_fact n : (n ^ n <= 4 ^ n * fact n)%nat.
Proof.
  induction n as [|n IH]; [simpl; lia|].
  pose proof (succ_pow_le n) as H.
  replace (S n) with (n + 1)%nat at 1 2 by lia.
  rewrite Nat.add_1_r at 2; rewrite Nat.pow_succ_r'.
  rewrite Nat.add_1_r, Nat.pow_succ_r'; simpl fact.
  rewrite Nat.add_1_r in H.
  nia.
Qed.

(* 8 (n+1)^n <= 27 n^n, from 2 (3n+1)^n <= 3 (3n)^n and (3n+3)(3n)^2 <= (3n+1)^3 *)
Lemma succ_pow_le' n : (8 * (n + 1) ^ n <= 27 * n ^ n)%nat.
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

(* n^n 8^n <= 27^n n! *)
Lemma pow_le_fact' n : (n ^ n * 8 ^ n <= 27 ^ n * fact n)%nat.
Proof.
  induction n as [|n IH]; [simpl; lia|].
  pose proof (Nat.mul_le_mono_r _ _ (8 ^ n) (succ_pow_le' n)) as H.
  apply (Nat.mul_le_mono_l _ _ 27) in IH.
  rewrite Nat.add_1_r in H; rewrite !Nat.pow_succ_r'; simpl fact.
  assert (H2 : (S n ^ n * 8 ^ n * 8 <= 27 ^ n * fact n * 27)%nat) by nia.
  apply (Nat.mul_le_mono_l _ _ (S n)) in H2; nia.
Qed.

Section TimeGerm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring TRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.


(* (n/8)^n / n! <= (1/2)^n *)
Lemma eighth_pow_fact n :
  ((inject_Z (Z.of_nat n) / 8) ^ Z.of_nat n / inject_Z (Z.of_nat (fact n)) <= (1 # 2) ^ Z.of_nat n)%Q.
Proof.
  assert (Hf : (0 < inject_Z (Z.of_nat (fact n)))%Q)
    by (pose proof (lt_O_fact n); unfold Qlt; simpl; lia).
  apply Qle_shift_div_r; [exact Hf|].
  unfold Qdiv; rewrite Qmult_power, Qpow_inject_nat.
  assert (E : ((1 # 2) ^ Z.of_nat n == inject_Z (Z.of_nat (4 ^ n)) * / 8 ^ Z.of_nat n)%Q).
  { rewrite <- Qpow_inject_nat, <- Qinv_power, <- Qmult_power; apply Qpower_comp; [reflexivity|].
    reflexivity. }
  rewrite E, <- Qinv_power.
  pose proof (pow_le_fact n) as H.
  assert (H8 : (0 <= (/ 8) ^ Z.of_nat n)%Q)
    by (apply Qpow_nonneg; unfold QArith_base.Qle; simpl; lia).
  apply (Qle_trans _ (inject_Z (Z.of_nat (4 ^ n * fact n)) * (/ 8) ^ Z.of_nat n)).
  - apply Qmult_le_compat_r; [|exact H8]; rewrite <- Zle_Qle; lia.
  - apply Qle_lteq; right; rewrite Nat2Z.inj_mul, inject_Z_mult; ring.
Qed.

(* sum of (1/2)^n over distinct n is at most 2 *)
Lemma half_pow_sum s N :
  (fold_right (fun n acc => (1 # 2) ^ Z.of_nat n + acc)%Q 0%Q (seq s N)
   == 2 * (1 # 2) ^ Z.of_nat s - 2 * (1 # 2) ^ Z.of_nat (s + N))%Q.
Proof.
  revert s; induction N as [|N IH]; intros s; simpl.
  - rewrite Nat.add_0_r; ring.
  - rewrite IH, (Qpow_S _ s); replace (S s + N)%nat with (s + S N)%nat by lia; ring.
Qed.

Lemma half_pow_list (L : list nat) : NoDup L ->
  lsum (fun n => inject_Q ((1 # 2) ^ Z.of_nat n)) L <= (inject_Q 2 : R).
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
    pose proof (Qpow_nonneg (1 # 2) (0 + N) ltac:(unfold QArith_base.Qle; simpl; lia)).
    change ((1#2)^Z.of_nat 0)%Q with 1%Q; lra.
Qed.

Context {J : Type} `{IndexSet J}.
Context {A : Type} `{NormedAlgebra (CR := CR) A}.

(* The Taylor coefficients (D_F^n q)(0) form a time germ of radius rho / (8 M) and bound 2 K. *)
Theorem time_germ_bound (F : H[J, A]^idx_dim) q rho M K :
  (0 < rho)%Q -> (0 < M)%Q ->
  (forall i, (i < idx_dim)%nat -> l1_bounded (F\_i) rho M) -> l1_bounded q rho K ->
  l1_bounded (fun n : nat => Nat.iter n (lie_deriv F) q idx0) (rho / (8 * M)) (2 * K).
Proof.
  intros Hrho HM HF Hq L HL.
  (* K >= 0, from the empty sum *)
  assert (HK : (0 <= K)%Q).
  { destruct (Qlt_le_dec K 0) as [Hn|Hp]; [|exact Hp].
    exfalso; pose proof (Hq [] (NoDup_nil _)) as H0'; simpl in H0'.
    apply H0'; eapply CRlt_le_trans; [apply CR_of_Q_lt, Hn|]; apply CRle_refl. }
  assert (Hs : (0 <= rho / (8 * M))%Q) by (apply Qle_shift_div_l; lra).
  rewrite weighted_sum_terms.
  apply (le_trans _ (lsum (fun n => inject_Q K * inject_Q ((1 # 2) ^ Z.of_nat n)) L)).
  2: { rewrite <- lsum_mul_l, (archimedean.Qmult 2 K), mulC.
       rewrite (mulC _ (inject_Q K)), (mulC (inject_Q 2)).
       apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle, HK|apply half_pow_list, HL]. }
  (* each term: |tau_n| s^n / n! <= K (n M / rho)^n s^n / n! = K (n/8)^n / n! <= K (1/2)^n *)
  apply lsum_le; intros n _; unfold weight_term.
  pose proof (taylor_coefficient_bound F q rho M K n Hrho ltac:(lra) HF Hq) as Hb.
  assert (Hw : 0 <= inject_Q (hurwitz_weight (rho / (8 * M)) n))
    by (rewrite <- Q0; apply archimedean.Qle, hurwitz_weight_nonneg, Hs).
  eapply le_trans; [rewrite (mulC (norm _)); exact (mul_le_compat_pos Hw Hb)|].
  rewrite <- !archimedean.Qmult; apply archimedean.Qle.
  unfold hurwitz_weight; rewrite nat_degree, nat_fact.
  assert (E : ((inject_Z (Z.of_nat n) * M / rho) ^ Z.of_nat n * (rho / (8 * M)) ^ Z.of_nat n
               == (inject_Z (Z.of_nat n) / 8) ^ Z.of_nat n)%Q).
  { rewrite <- Qmult_power; apply Qpower_comp; [|reflexivity]; field; split; lra. }
  apply (Qle_trans _ (K * ((inject_Z (Z.of_nat n) / 8) ^ Z.of_nat n / inject_Z (Z.of_nat (fact n))))).
  - apply Qle_lteq; right; rewrite <- E; unfold Qdiv.
    set (a := ((inject_Z (Z.of_nat n) * M * / rho) ^ Z.of_nat n)%Q).
    set (b := ((rho * / (8 * M)) ^ Z.of_nat n)%Q); ring.
  - rewrite Qmult_comm, (Qmult_comm K); apply Qmult_le_compat_r; [apply eighth_pow_fact|exact HK].
Qed.
End TimeGerm.
