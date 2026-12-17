(* The solver's step as the evaluation of an analytic germ, and its derivative.
   For y' = p(y) and a point y0, let fs = p shifted to y0 and D = lie_deriv fs.  The
   Hurwitz coefficients (D^n x_i)(0) of component i have weighted l1 norm at most 2^(k+1)
   at radius 1/(2 Rc) (poly_coeff_rate, polyhurwitz.v), so they form a germ (sol_germ);
   the step value at |t| <= rad = 1/(4 Rb), Rc <= Rb = 4 M 2^-k, is its value germ_eval
   (germeval.v).  The value is the limit of the Taylor partial sums sum_n c_n t^n,
   c_n = (D^n x_i)(0) / n!, with |c_n| <= 2^k Rc^n; by ps_derivative its derivative on
   [-r, r] is the limit of the differentiated series.  The value needs a proof of
   |t| <= r, so the solution is made a total function with
   clamp t = (|t| + r - |t - r|) / 2, which lies in [0, r] and is t on [0, r] (see sol). *)
From Stdlib Require Import QArith Qpower Qround ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean realpowers tuple polynomial combinatorics polyivp.
Require Import derivative polyderivative psderivative seriesproduct formalsolution liederiv indexset maxnorm normedspace germ germeval formalbound polyhurwitz listsum.

(* rational powers of 1/2 *)
Fixpoint qhalf n : Q := match n with O => 1%Q | S n => (Qmake 1 2 * qhalf n)%Q end.

Lemma qhalf_nonneg n : (0 <= qhalf n)%Q.
Proof. induction n; simpl; [discriminate|]. apply Qmult_le_0_compat; [discriminate|auto]. Qed.

Lemma qhalf_le n : (qhalf n * (inject_Z (Z.of_nat n) + 1) <= 1)%Q.
Proof.
  induction n; simpl qhalf; [compute; discriminate|].
  rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus.
  pose proof (qhalf_nonneg n). pose proof (nat_Q_nonneg n).
  change (inject_Z 1) with 1%Q.
  assert (0 <= qhalf n * inject_Z (Z.of_nat n))%Q by (apply Qmult_le_0_compat; auto). nra.
Qed.

Lemma qhalf_qpow n : (qhalf n == qpow (Qmake 1 2) n)%Q.
Proof. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. Qed.

Lemma qhalf_small eps : (0 < eps)%Q -> exists N0, forall n, (N0 <= n)%nat -> (qhalf n <= eps)%Q.
Proof.
  intros He. destruct (Qarchimedean (Qinv eps)) as [p Hp]. exists (Pos.to_nat p). intros n Hn.
  assert (P : (Qmake (Z.pos p) 1 <= inject_Z (Z.of_nat n))%Q).
  { change (inject_Z (Z.pos p) <= inject_Z (Z.of_nat n))%Q. rewrite <- Zle_Qle. rewrite <- positive_nat_Z. lia. }
  assert (E : Qeq (eps * Qinv eps) 1) by (apply Qmult_inv_r; intro; lra).
  pose proof (qhalf_le n). pose proof (qhalf_nonneg n).
  set (ie := Qinv eps) in *. set (h := qhalf n) in *.
  set (m := inject_Z (Z.of_nat n)) in *. set (pp := Qmake (Z.pos p) 1) in *.
  clearbody ie h m pp.
  assert (B1 : (0 <= h * (m + 1 - ie))%Q) by (apply Qmult_le_0_compat; lra).
  assert (B2 : Qeq (h * (eps * ie)) h) by (rewrite E; ring).
  assert (B3 : (0 <= (1 - h * ie) * eps)%Q) by (apply Qmult_le_0_compat; lra).
  lra.
Qed.

Section Half.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring HRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma two_nonneg : 0 <= (#2 : R).
Proof. rewrite ntimes_embed; apply ntimes_nonneg, le_0_1. Qed.


Lemma npow_monotone x y n : 0 <= x -> x <= y -> npow x n <= npow (y : R) n.
Proof. intros. induction n; simpl; [apply le_refl|]. apply mul_le_le_compat_pos; auto. apply npow_pos; auto. Qed.

Lemma npow_inv2_qhalf n : npow inv2 n == inject_Q (qhalf n).
Proof.
  induction n; simpl npow; simpl qhalf.
  - rewrite Q1. reflexivity.
  - rewrite IHn, archimedean.Qmult. reflexivity.
Qed.

Lemma two_inv2 : (1 + 1) * inv2 == 1.
Proof.
  pose proof (inv_Sn_spec 1) as E. unfold inv2.
  setoid_replace (1 + 1 : R) with (ntimes 2 1) by (simpl; ring). exact E.
Qed.

Lemma inv2_twice u : inv2 * ((1 + 1) * u) == u.
Proof. setoid_replace (inv2 * ((1 + 1) * u)) with (((1 + 1) * inv2) * u) by ring. rewrite two_inv2. ring. Qed.

Section Clamp.
Variables (b : R) (b0 : 0 <= b).

(* clamp b t = (|t| + b - |t - b|) / 2 lies in [0, b], is t on [0, b], 0 for t <= 0 and b for t >= b *)
Definition clamp t := inv2 * (abs t + b - abs (t - b)).

Lemma sub_nonneg u v : u <= v -> 0 <= v - u.
Proof. intros. setoid_replace (0 : R) with (u - u) by ring. apply le_plus_compat. auto. Qed.

Lemma clamp_nonneg t : 0 <= clamp t.
Proof.
  apply mul_pos_pos; [apply inv2_pos|].
  apply sub_nonneg. rewrite <- (abs_pos b) at 2 by apply b0. apply abs_sub_le.
Qed.

Lemma clamp_le t : clamp t <= b.
Proof.
  unfold clamp. rewrite <- (inv2_twice b) at 3.
  apply mul_le_compat_pos; [apply inv2_pos|].
  setoid_replace ((1 + 1) * b) with ((abs (t - b) + b) + b - abs (t - b)) by ring.
  apply le_plus_compat. apply le_plus_compat.
  setoid_replace t with ((t - b) + b) at 1 by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite (abs_pos b) by apply b0. apply le_refl.
Qed.

Lemma clamp_id t : in_interval 0 b t -> clamp t == t.
Proof.
  intros [T0 T1]. unfold clamp. rewrite (abs_pos t T0), (abs_neg (t - b)).
  - setoid_replace (t + b - - (t - b)) with ((1 + 1) * t) by ring. apply inv2_twice.
  - setoid_replace (0 : R) with (b - b) by ring. apply le_plus_compat. auto.
Qed.

(* clamp u = 0 for u <= 0 *)
Lemma clamp_low u : u <= 0 -> clamp u == 0.
Proof.
  intros U. pose proof b0 as B0. unfold clamp.
  rewrite (abs_neg u U), (abs_neg (u - b)).
  - ring.
  - setoid_replace (u - b) with (u + - b) by ring. setoid_replace (0 : R) with (0 + 0) by ring.
    apply le_le_plus_le; auto. setoid_replace (- b) with (0 - b) by ring.
    setoid_replace (0 : R) with (b - b) at 2 by ring. apply le_plus_compat. auto.
Qed.

Lemma clamp_high u : b <= u -> clamp u == b.
Proof.
  intros U. unfold clamp. rewrite (abs_pos u (le_trans _ _ _ b0 U)), (abs_pos (u - b)) by (apply sub_nonneg; auto).
  setoid_replace (u + b - (u - b)) with ((1 + 1) * b) by ring. apply inv2_twice.
Qed.

(* the symmetric clamp sclamp t = (|t + b| - |t - b|) / 2 lies in [-b, b] and is t on [-b, b] *)
Definition sclamp t := inv2 * (abs (t + b) - abs (t - b)).

Lemma abs_between u v : - v <= u -> u <= v -> abs u <= v.
Proof.
  intros X0 X1. apply (le_cases 0 u); intros S.
  - rewrite abs_pos; auto.
  - rewrite abs_neg; auto. setoid_replace (- u) with (- u + 0) by ring.
    setoid_replace v with (- u + (v + u)) by ring. apply le_le_plus_le; [apply le_refl|].
    setoid_replace (0 : R) with (- v + v) by ring. setoid_replace (v + u) with (u + v) by ring.
    apply le_plus_compat. auto.
Qed.

Lemma sclamp_abs t : abs (sclamp t) <= b.
Proof.
  assert (B2 : 0 <= (1 + 1) * b) by (apply mul_pos_pos; [apply lt_0_2|exact b0]).
  assert (A2 : abs ((1 + 1) * b) == (1 + 1) * b) by (apply abs_pos, B2).
  unfold sclamp. rewrite abs_mult, (abs_pos inv2) by apply inv2_pos.
  apply (le_trans _ (inv2 * ((1 + 1) * b))); [|rewrite inv2_twice; apply le_refl].
  apply mul_le_compat_pos; [apply inv2_pos|]. apply abs_between.
  - setoid_replace (- ((1 + 1) * b)) with ((abs (t - b) - (1 + 1) * b) - abs (t - b)) by ring.
    apply le_plus_compat.
    setoid_replace (abs (t + b)) with ((abs (t + b) + (1 + 1) * b) - (1 + 1) * b) by ring.
    apply le_plus_compat. setoid_replace (t - b) with ((t + b) + - ((1 + 1) * b)) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp, A2. apply le_refl.
  - setoid_replace ((1 + 1) * b) with ((abs (t - b) + (1 + 1) * b) - abs (t - b)) by ring.
    apply le_plus_compat. setoid_replace (t + b) with ((t - b) + (1 + 1) * b) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). rewrite A2. apply le_refl.
Qed.

Lemma sclamp_id t : in_interval (- b) b t -> sclamp t == t.
Proof.
  intros [T0 T1]. unfold sclamp. rewrite (abs_pos (t + b)), (abs_neg (t - b)).
  - setoid_replace (t + b - - (t - b)) with ((1 + 1) * t) by ring. apply inv2_twice.
  - setoid_replace (0 : R) with (b - b) by ring. apply le_plus_compat. auto.
  - setoid_replace (0 : R) with (- b + b) by ring. apply le_plus_compat. auto.
Qed.

Lemma sclamp_proper t1 t2 : t1 == t2 -> sclamp t1 == sclamp t2.
Proof. intros E. unfold sclamp. rewrite E. reflexivity. Qed.
End Clamp.
End Half.

(* one variable: coefficients with |c_n| rho^n / n! <= K 2^-n have weighted norm <= 2 K *)
Section Geometric.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring GRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma lsum_geometric (K : R) m : lsum (fun n => K * npow inv2 n) (seq 0 m) + (1 + 1) * K * npow inv2 m == (1 + 1) * K.
Proof.
  induction m; [simpl; ring|].
  rewrite seq_S, lsum_app. simpl lsum at 2. cbn [npow].
  setoid_replace (lsum (fun n => K * npow inv2 n) (seq 0 m) + (K * npow inv2 m + 0) + (1 + 1) * K * (inv2 * npow inv2 m))
    with (lsum (fun n => K * npow inv2 n) (seq 0 m) + (1 + 1) * K * npow inv2 m + K * npow inv2 m * (((1 + 1) * inv2) - 1)) by ring.
  rewrite two_inv2, IHm. ring.
Qed.

Lemma l1_bounded_geometric {V} `{NormedSpace (CR := CR) V} (c : nat -> V) (rho K : Q) : (0 <= K)%Q ->
  (forall n, `|c n| * inject_Q (hurwitz_weight rho n) <= inject_Q K * npow inv2 n) ->
  l1_bounded (J := nat) c rho (2 * K).
Proof.
  intros K0 Hc L HL. rewrite weighted_sum_terms.
  assert (H0 : forall n, 0 <= inject_Q K * npow (inv2 : R) n)
    by (intros; apply mul_pos_pos; [rewrite <- Q0; apply Qle, K0|apply npow_pos, inv2_pos]).
  apply (le_trans _ (lsum (fun n => inject_Q K * npow inv2 n) L)); [apply lsum_le; intros; apply Hc|].
  apply (le_trans _ (lsum (fun n => inject_Q K * npow inv2 n) (seq 0 (S (list_max L))))).
  { apply (lsum_incl Nat.eq_dec); auto. intros a Ha. apply in_seq. split; [lia|].
    pose proof (proj1 (list_max_le L (list_max L)) (le_n _)) as F. rewrite Forall_forall in F.
    specialize (F a Ha). lia. }
  pose proof (lsum_geometric (inject_Q K) (S (list_max L))) as E.
  apply (le_trans _ ((1 + 1) * inject_Q K)).
  - rewrite <- E. setoid_replace (lsum (fun n => inject_Q K * npow inv2 n) (seq 0 (S (list_max L))))
      with (lsum (fun n => inject_Q K * npow inv2 n) (seq 0 (S (list_max L))) + 0) at 1 by ring.
    apply le_le_plus_le; [apply le_refl|]. apply mul_pos_pos; [|apply npow_pos, inv2_pos].
    apply mul_pos_pos; [|rewrite <- Q0; apply Qle, K0]. rewrite <- Q1, <- archimedean.Qplus, <- Q0. apply Qle. discriminate.
  - rewrite <- Q1, <- archimedean.Qplus, <- archimedean.Qmult. apply le_refl.
Qed.
End Geometric.

(* the solver's truncation error: a sharper tail bound for one-variable germs whose terms
   decay geometrically *)
Section GeometricTail.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring GTRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{BanachSpace (CR := CR) E}.

(* geometric decay of the terms: if |t^n c_n / n!| <= K th^n with 2 th <= 1, then the value
   is within 2 K th^N of the partial sum of the first N terms *)
Theorem germ_eval_geometric (g : germ (J := nat) (E := E)) t Ht (K th : R) N :
  0 <= th -> (1 + 1) * th <= 1 ->
  (forall n, `|vscale (npow t n) (germ_taylor g n)| <= K * npow th n) ->
  `|vsub (germ_eval g (real_point t) Ht) (vps_sum (germ_taylor g) t N)| <= (1 + 1) * K * npow th N.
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
      setoid_replace (1 : R) with (1 + 0 : R) at 1 by ring; apply le_le_plus_le; [apply le_refl|apply le_0_1]|exact K0]|].
    apply npow_pos, Th0.
  - apply (le_trans _ _ _ Ev). unfold m'. rewrite npow_plus.
    setoid_replace (npow inv2 (N + m) * npow inv2 p * inject_Q (germ_bound g))
      with (npow (inv2 : R) (N + m) * (npow inv2 p * inject_Q (germ_bound g))) by ring.
    apply (le_trans _ (npow (inv2 : R) (N + m) * 1)).
    + apply mul_le_compat_pos; [apply npow_pos, inv_Sn_pos|apply inv2_ceiling].
    + rewrite mul1. apply npow_inv2_anti. lia.
Qed.
End GeometricTail.

Section Solver.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Variables (d : nat) (p : (@mpoly R (S d))^(S d)) (y0 : R^(S d)).
(* the coefficient bound uses the weight 2^k *)
Variable k : nat.

Definition fs := shift_mpoly p y0.
Definition Kb := npow (#2 : R) k.
(* M = max(2^k, weighted l1 norm of fs with weight 2^k) >= 1 *)
Definition Mw := poly_M (npow #2 k) p y0.
(* the rate Rb = 4 M 2^-k and the step radius rad = 1/(4 Rb) *)
Definition Rb := inject_Q 4 * Mw * npow inv2 k.
Definition rad := inv_approx (inject_Q 4 * Rb).

Lemma one_le_two_pow' n : 1 <= npow (#2 : R) n.
Proof.
  induction n; [apply le_refl|]. change (npow (#2 : R) (S n)) with (#2 * npow (#2 : R) n).
  apply (le_trans _ (1 * 1)); [rewrite mul1; apply le_refl|].
  apply mul_le_le_compat_pos; [apply le_0_1|apply le_0_1| |exact IHn].
  rewrite embNatQ, <- Q1. apply Qle. unfold QArith_base.Qle; simpl; lia.
Qed.

Lemma two_pow_inv2 n : npow (#2 : R) n * npow inv2 n == 1.
Proof.
  assert (T : (#2 : R) == 1 + 1) by (rewrite ntimes_embed; simpl; ring).
  induction n; [cbn [npow]; ring|]. cbn [npow].
  setoid_replace (#2 * npow #2 n * (inv2 * npow inv2 n)) with ((#2 * inv2) * (npow (#2 : R) n * npow inv2 n)) by ring.
  rewrite IHn, T, two_inv2. ring.
Qed.

Lemma Kb_le_Mw : Kb <= Mw.
Proof. apply max_le_left. Qed.

Lemma Mw_ge1 : 1 <= Mw.
Proof. apply (le_trans _ _ _ (one_le_two_pow' k)), Kb_le_Mw. Qed.

Lemma Rb_ge : inject_Q 4 <= Rb.
Proof.
  unfold Rb. rewrite <- (mul1 (inject_Q 4)) at 1. rewrite mulA. apply mul_le_compat_pos; [apply inject_Q_nonneg'; discriminate|].
  rewrite <- (two_pow_inv2 k). rewrite !(mulC _ (npow inv2 k)). apply mul_le_compat_pos; [apply npow_pos, inv2_pos|apply Kb_le_Mw].
Qed.

Lemma four_Rb_ge1 : 1 <= inject_Q 4 * Rb.
Proof.
  apply (le_trans _ (inject_Q 4 * inject_Q 4)).
  - rewrite <- archimedean.Qmult, <- Q1. apply Qle. discriminate.
  - apply mul_le_compat_pos; [apply inject_Q_nonneg'; discriminate|apply Rb_ge].
Qed.

Lemma rad_spec : inject_Q 4 * Rb * rad == 1.
Proof. apply inv_approx_spec, four_Rb_ge1. Qed.

Lemma rad_nonneg : 0 <= rad.
Proof. apply inv_approx_pos, four_Rb_ge1. Qed.

(* the Hurwitz coefficients (D^n x_j)(0) and Taylor coefficients c_n = (D^n x_j)(0) / n!
   of component j of the solution, and the coefficient vectors *)
Definition gcoeff j n := (Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0].
Definition coeff j n := ![n] * gcoeff j n.

Lemma coeff_iter j n : coeff j n == ![n] * (Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0].
Proof. reflexivity. Qed.

Definition gcoeffs n : R^(S d) := proj1_sig (seq_to_tuple (def := 0) (fun j => gcoeff j n) (S d)).
Definition coeffs n : R^(S d) := vscale (![n]) (gcoeffs n).

Lemma gcoeffs_nth n j : (j < S d)%nat -> (gcoeffs n) \_ j = gcoeff j n.
Proof. intros Hj. unfold gcoeffs. destruct seq_to_tuple as [x Hx]. simpl. apply Hx, Hj. Qed.

Lemma coeffs_nth n j : (j < S d)%nat -> (coeffs n) \_ j == coeff j n.
Proof.
  intros Hj. change (coeffs n) with (scalar_mult (![n]) (gcoeffs n)).
  rewrite scalar_mult_spec, gcoeffs_nth by auto. reflexivity.
Qed.

(* |c_n| <= Kb Rc^n with Rc = 27/8 q 2^-k for a rational q, M <= q <= 32/27 M, from the formal bound *)
Lemma Qpos_inj (q : Q) : (0 <= q)%Q -> 0 <= (inject_Q q : R).
Proof. intros H. rewrite <- Q0. apply archimedean.Qle, H. Qed.

Lemma M_lt : CRlt CR Mw (inject_Q (Qmake 32 27) * Mw).
Proof.
  pose proof Mw_ge1 as M1.
  apply (CRlt_le_trans _ (Mw + inject_Q (Qmake 5 27))).
  - apply (CRle_lt_trans _ (Mw + inject_Q 0)).
    + rewrite Q0, add0. apply le_refl.
    + apply CRplus_lt_compat_l, CR_of_Q_lt. reflexivity.
  - assert (E : inject_Q (Qmake 32 27) == (1 + inject_Q (Qmake 5 27) : R)).
    { rewrite <- Q1, <- archimedean.Qplus. apply injectQ_proper. reflexivity. }
    rewrite E. setoid_replace ((1 + inject_Q (Qmake 5 27)) * Mw) with (Mw + inject_Q (Qmake 5 27) * Mw) by ring.
    apply le_le_plus_le; [apply le_refl|]. rewrite <- (mul1 (inject_Q _)) at 1.
    apply mul_le_compat_pos; [apply Qpos_inj; discriminate|exact M1].
Qed.

Definition qM : Q := projT1 (CR_Q_dense CR _ _ M_lt).
Definition rhoQ : Q := (2 ^ Z.of_nat k)%Q.
Definition RcQ : Q := (Qmake 27 8 * qM / rhoQ)%Q.
Definition Rc := inject_Q RcQ.

Lemma rhoQ_pos : (0 < rhoQ)%Q.
Proof. apply Qpower_0_lt. reflexivity. Qed.

Lemma rhoQ_spec : npow (#2 : R) k == inject_Q rhoQ.
Proof. unfold rhoQ. rewrite <- npow_inject_Qpower. reflexivity. Qed.

Lemma rho_pow n : npow (npow (#2 : R) k) n == inject_Q (rhoQ ^ Z.of_nat n).
Proof. rewrite <- npow_inject_Qpower. apply (npow_proper n). apply rhoQ_spec. Qed.

Lemma inv_rhoQ : inject_Q (/ rhoQ) == npow (inv2 : R) k.
Proof.
  assert (E : inject_Q (/ rhoQ) * inject_Q rhoQ == (1 : R)).
  { apply injectQ_inv. apply Qnot_eq_sym, Qlt_not_eq, rhoQ_pos. }
  rewrite <- (mul1 (inject_Q (/ rhoQ))), <- (two_pow_inv2 k), rhoQ_spec, <- mulA, E.
  rewrite mulC, mul1. reflexivity.
Qed.

Lemma qM_spec : Mw <= inject_Q qM /\ inject_Q qM <= inject_Q (Qmake 32 27) * Mw.
Proof. unfold qM; destruct (CR_Q_dense CR _ _ M_lt) as [q [H1 H2]]; split; apply CRlt_asym; assumption. Qed.

Lemma qM_ge1 : (1 <= qM)%Q.
Proof. apply (Qle_of (R := CR)). rewrite Q1. apply (le_trans _ _ _ Mw_ge1), qM_spec. Qed.

Lemma RcQ_pos : (0 < RcQ)%Q.
Proof.
  unfold RcQ. apply Qlt_shift_div_l; [apply rhoQ_pos|]. rewrite Qmult_0_l.
  apply Qmult_lt_0_compat; [reflexivity|]. apply (Qlt_le_trans _ 1); [reflexivity|apply qM_ge1].
Qed.

Lemma Rc_nonneg : 0 <= Rc.
Proof. apply Qpos_inj, Qlt_le_weak, RcQ_pos. Qed.

Lemma coeff_bound j n : abs (coeff j n) <= Kb * npow Rc n.
Proof.
  unfold coeff, gcoeff. rewrite abs_mult, (abs_pos (![n])) by apply invfact_pos.
  unfold Kb, Rc, RcQ. rewrite rhoQ_spec.
  apply (poly_coeff_rate _ _ _ (npow #2 k)); [apply rhoQ_pos|apply npow_pos, two_nonneg|apply rho_pow|apply (Qle_trans _ 1); [discriminate|apply qM_ge1]|].
  apply (le_trans _ Mw); [apply max_le_right|apply qM_spec].
Qed.

Lemma coeffs_bound n : `|coeffs n| <= Kb * npow Rc n.
Proof.
  apply max_norm_lub; [apply mul_pos_pos; [unfold Kb; apply npow_pos, two_nonneg|apply npow_pos, Rc_nonneg]|].
  intros j Hj. rewrite coeffs_nth by auto. apply coeff_bound.
Qed.

Lemma Rc_le_Rb : Rc <= Rb.
Proof.
  unfold Rc, RcQ, Rb. unfold Qdiv. rewrite !archimedean.Qmult, inv_rhoQ.
  rewrite !(mulC _ (npow inv2 k)). apply mul_le_compat_pos; [apply npow_pos, inv2_pos|].
  apply (le_trans _ (inject_Q (Qmake 27 8) * (inject_Q (Qmake 32 27) * Mw))).
  { apply mul_le_compat_pos; [apply Qpos_inj; discriminate|apply qM_spec]. }
  assert (F : inject_Q (Qmake 27 8) * inject_Q (Qmake 32 27) == (inject_Q 4 : R))
    by (rewrite <- archimedean.Qmult; apply injectQ_proper; reflexivity).
  rewrite <- mulA, F. apply le_refl.
Qed.

Lemma rad_Rc : (1 + 1) * (rad * Rc) <= 1.
Proof.
  pose proof rad_spec as E. pose proof rad_nonneg as R0.
  apply (le_trans _ ((1 + 1) * (rad * Rb))).
  { apply mul_le_compat_pos; [apply (le_trans _ 1); [apply le_0_1|]; setoid_replace (1 : R) with (1 + 0) at 1 by ring; apply le_le_plus_le; [apply le_refl|apply le_0_1]|].
    apply mul_le_compat_pos; [exact R0|apply Rc_le_Rb]. }
  assert (F : inject_Q 4 == (1 + 1) * (1 + 1 : R)) by (rewrite <- Q1, <- !archimedean.Qplus, <- archimedean.Qmult; apply injectQ_proper; reflexivity).
  rewrite F in E. apply le_iff_le0.
  setoid_replace (1 - (1 + 1) * (rad * Rb)) with ((1 + 1) * (rad * Rb)) by (rewrite <- E at 1; ring).
  apply mul_pos_pos; [apply (le_trans _ 1); [apply le_0_1|]; setoid_replace (1 : R) with (1 + 0) at 1 by ring; apply le_le_plus_le; [apply le_refl|apply le_0_1]|].
  apply mul_pos_pos; [exact R0|]. apply (le_trans _ _ _ Rc_nonneg Rc_le_Rb).
Qed.

(* the solution germ: Hurwitz coefficients gcoeff, radius 1/(2 Rc), bound 2^(k+1) *)
Definition rhoG : Q := (/ (2 * RcQ))%Q.

Lemma rhoG_pos : (0 < rhoG)%Q.
Proof. apply Qinv_lt_0_compat. apply Qmult_lt_0_compat; [reflexivity|apply RcQ_pos]. Qed.

Lemma RcQ_rhoG : Qeq (RcQ * rhoG)%Q (Qmake 1 2 * 1)%Q.
Proof. unfold rhoG. field. apply Qnot_eq_sym, Qlt_not_eq, RcQ_pos. Qed.

Lemma rhoG_RcQ : Qeq (rhoG / 2 * (4 * RcQ))%Q 1%Q.
Proof. unfold rhoG. field. apply Qnot_eq_sym, Qlt_not_eq, RcQ_pos. Qed.

Lemma invfact_Q n : (![n] : R) == inject_Q (Qmake 1 (Pos.of_nat (fact n))).
Proof.
  rewrite <- inv_fact_inv_factorial. induction n; [simpl; rewrite Q1; reflexivity|].
  simpl inv_fact. rewrite IHn. unfold inject_nat_inv. rewrite <- archimedean.Qmult. apply injectQ_proper.
  change (fact (S n)) with (S n * fact n)%nat. rewrite Nat2Pos.inj_mul by (try lia; apply fact_neq_0). reflexivity.
Qed.

Lemma gcoeffs_l1 : l1_bounded (J := nat) (E := R^(S d)) gcoeffs rhoG (2 * rhoQ).
Proof.
  apply l1_bounded_geometric; [apply Qlt_le_weak, rhoQ_pos|]. intros n.
  assert (W : inject_Q (hurwitz_weight rhoG n) == ![n] * npow (inject_Q rhoG) n).
  { unfold hurwitz_weight. rewrite nat_degree, nat_fact, invfact_Q, npow_inject_Qpower, <- archimedean.Qmult.
    apply injectQ_proper. unfold Qdiv. rewrite Qmult_comm. apply Qmult_comp; [|reflexivity].
    rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0. rewrite positive_nat_Z. reflexivity. }
  rewrite W. setoid_replace (`|gcoeffs n| * (![n] * npow (inject_Q rhoG) n)) with (`|coeffs n| * npow (inject_Q rhoG) n)
    by (unfold coeffs; rewrite norm_scale, (abs_pos (![n])) by apply invfact_pos; ring).
  apply (le_trans _ (Kb * npow Rc n * npow (inject_Q rhoG) n)).
  { rewrite !(mulC _ (npow (inject_Q rhoG) n)). apply mul_le_compat_pos; [apply npow_pos, Qpos_inj, Qlt_le_weak, rhoG_pos|apply coeffs_bound]. }
  assert (E : Rc * inject_Q rhoG == inv2).
  { unfold Rc. rewrite <- archimedean.Qmult. pose proof (npow_inv2_qhalf 1) as H1. cbn [npow qhalf] in H1. rewrite mul1 in H1.
    rewrite H1. apply injectQ_proper. apply RcQ_rhoG. }
  unfold Kb. rewrite rhoQ_spec, mulA, <- npow_mult, (npow_proper n _ _ E). apply le_refl.
Qed.

(* the solution germ in R^(d+1): Hurwitz coefficients gcoeffs, radius 1/(2 Rc), bound 2^(k+1) *)
Definition sol_germ : germ (J := nat) (E := R^(S d)) :=
  {| germ_coeffs := gcoeffs; germ_radius := rhoG; germ_bound := 2 * rhoQ;
     germ_radius_pos := rhoG_pos; germ_l1 := gcoeffs_l1 |}.

(* rad <= rho/2: the step radius is in the domain of evaluation *)
Lemma rad_half : rad <= inject_Q (rhoG / 2).
Proof.
  assert (E : inject_Q (rhoG / 2) * (inject_Q 4 * Rc) == 1).
  { unfold Rc. rewrite <- !archimedean.Qmult, <- Q1. apply injectQ_proper. apply rhoG_RcQ. }
  assert (H0 : 0 <= inject_Q (rhoG / 2) : Prop) by (apply Qpos_inj, Qle_shift_div_l; [reflexivity|rewrite Qmult_0_l; apply Qlt_le_weak, rhoG_pos]).
  setoid_replace rad with (rad * (inject_Q (rhoG / 2) * (inject_Q 4 * Rc))) by (rewrite E; ring).
  apply (le_trans _ (rad * (inject_Q (rhoG / 2) * (inject_Q 4 * Rb)))).
  - apply mul_le_compat_pos; [apply rad_nonneg|]. apply mul_le_compat_pos; [exact H0|].
    apply mul_le_compat_pos; [apply Qpos_inj; discriminate|apply Rc_le_Rb].
  - setoid_replace (rad * (inject_Q (rhoG / 2) * (inject_Q 4 * Rb))) with (inject_Q (rhoG / 2) * (inject_Q 4 * Rb * rad)) by ring.
    rewrite rad_spec, mul1. apply le_refl.
Qed.

Lemma half_radius t : abs t <= rad -> in_half_radius sol_germ (real_point t).
Proof.
  intros H. apply in_half_radius_real.
  cbn [germ_radius sol_germ]. exact (le_trans _ _ _ H rad_half).
Qed.

(* the value of the step at |t| <= rad: the germ evaluated at t *)
Definition sol_value t (Ht : abs t <= rad) : R^(S d) := germ_eval sol_germ (real_point t) (half_radius t Ht).

Lemma germ_taylor_coeffs n : germ_taylor sol_germ n == coeffs n.
Proof. unfold germ_taylor, coeffs. cbn [germ_coeffs sol_germ]. rewrite invfact_Q. reflexivity. Qed.

Lemma vps_sum_coeffs t N : vps_sum (germ_taylor sol_germ) t N == vps_sum coeffs t N.
Proof. unfold vps_sum. apply vsum_ext. intros. rewrite germ_taylor_coeffs. reflexivity. Qed.

Definition pB : nat := Z.to_nat (Qceiling (2 * rhoQ)).

(* the value is within 2^-n of the partial sum of n + pB terms *)
Lemma solution_approx t (Ht : abs t <= rad) n : `|vsub (sol_value t Ht) (vps_sum coeffs t (n + pB))| <= npow inv2 n.
Proof.
  pose proof (germ_eval_ps_sum sol_germ t (half_radius t Ht) (n + pB)) as A. rewrite vps_sum_coeffs in A.
  apply (le_trans _ _ _ A). rewrite npow_plus.
  setoid_replace (npow inv2 n * npow inv2 pB * inject_Q (germ_bound sol_germ)) with (npow (inv2 : R) n * (npow inv2 pB * inject_Q (germ_bound sol_germ))) by ring.
  rewrite <- (mul1 (npow inv2 n)) at 2. apply mul_le_compat_pos; [apply npow_pos, inv2_pos|apply inv2_ceiling].
Qed.

Lemma solution_approx_ge t (Ht : abs t <= rad) n m : (n + pB <= m)%nat -> `|vsub (sol_value t Ht) (vps_sum coeffs t m)| <= npow inv2 n.
Proof.
  intros L. replace m with ((m - pB) + pB)%nat by lia.
  apply (le_trans _ _ _ (solution_approx t Ht (m - pB))). apply npow_inv2_anti. lia.
Qed.

(* truncation error: with |t| Rc <= th and 2 th <= 1 the first N terms are within 2 Kb th^N *)
Lemma solution_tail t (Ht : abs t <= rad) (th : R) N : 0 <= th -> (1 + 1) * th <= 1 -> abs t * Rc <= th ->
  `|vsub (sol_value t Ht) (vps_sum coeffs t N)| <= (1 + 1) * Kb * npow th N.
Proof.
  intros T0 T1 Tt. rewrite <- vps_sum_coeffs. unfold sol_value.
  apply (germ_eval_geometric sol_germ t (half_radius t Ht) Kb th N T0 T1).
  intros n. rewrite germ_taylor_coeffs, norm_scale.
  apply (le_trans _ (npow (abs t) n * (Kb * npow Rc n))).
  { change (abs (npow t n) * `|coeffs n| <= npow (abs t) n * (Kb * npow Rc n)).
    rewrite abs_of_npow. apply mul_le_compat_pos; [apply npow_pos, abs_nonneg|apply coeffs_bound]. }
  setoid_replace (npow (abs t) n * (Kb * npow Rc n)) with (Kb * npow (abs t * Rc) n) by (rewrite npow_mult; ring).
  apply mul_le_compat_pos; [unfold Kb; apply npow_pos, two_nonneg|].
  apply npow_monotone; [apply mul_pos_pos; [apply abs_nonneg|apply Rc_nonneg]|exact Tt].
Qed.

(* components: component j of the partial sums is the real partial sum of coeff j *)
Lemma vps_sum_nth (c : nat -> R^(S d)) t N j : (j < S d)%nat ->
  (vps_sum c t N) \_ j == ps_sum (fun n => (c n) \_ j) t N.
Proof.
  intros Hj. unfold vps_sum, ps_sum. rewrite vsum_nth by auto. apply sum_ext. intros n _.
  change (vscale (npow t n) (c n)) with (scalar_mult (npow t n) (c n)). rewrite scalar_mult_spec by auto. ring.
Qed.

Lemma component_dist (x : R^(S d)) t N j : (j < S d)%nat ->
  abs (x \_ j - ps_sum (coeff j) t N) <= `|vsub x (vps_sum coeffs t N)|.
Proof.
  intros Hj. assert (E1 : ps_sum (coeff j) t N == (vps_sum coeffs t N) \_ j).
  { rewrite vps_sum_nth by auto. unfold ps_sum. apply sum_ext. intros. rewrite coeffs_nth by auto. reflexivity. }
  rewrite E1, <- vsub_nth by auto. apply abs_le_max_norm; auto.
Qed.

Lemma solution_tail_nth t (Ht : abs t <= rad) (th : R) N j : (j < S d)%nat -> 0 <= th -> (1 + 1) * th <= 1 ->
  abs t * Rc <= th -> abs ((sol_value t Ht) \_ j - ps_sum (coeff j) t N) <= (1 + 1) * Kb * npow th N.
Proof. intros Hj T0 T1 Tt. apply (le_trans _ _ _ (component_dist _ t N j Hj)), solution_tail; auto. Qed.

Lemma eq_close x y : (forall eps, Qlt 0%Q eps -> abs (x - y) <= inject_Q eps) -> x == y.
Proof.
  intros C. assert (Z : abs (x - y) <= 0).
  { apply le_closed. intros eps He. setoid_replace (0 + inject_Q eps) with (inject_Q eps) by ring. auto. }
  assert (E : abs (x - y) == 0) by (apply le_anti_sym; auto; apply abs_nonneg).
  apply (proj1 (abs_zero (x - y))) in E. setoid_replace x with ((x - y) + y) by ring. rewrite E. ring.
Qed.

(* the step's value depends only on t, not on the proof of |t| <= r *)
Lemma solution_proper t1 t2 P1 P2 : t1 == t2 -> sol_value t1 P1 == sol_value t2 P2.
Proof.
  intros E. apply vsub_eq, le_closed. intros eps He.
  setoid_replace (0 + inject_Q eps) with (inject_Q eps) by ring.
  destruct (qhalf_small (eps * Qmake 1 2) ltac:(lra)) as [N HN]. specialize (HN N (Nat.le_refl _)).
  pose proof (solution_approx t1 P1 N) as A1.
  pose proof (solution_approx t2 P2 N) as A2.
  assert (Ea : vps_sum coeffs t1 (N + pB) == vps_sum coeffs t2 (N + pB))
    by (unfold vps_sum; apply vsum_ext; intros m _; rewrite (npow_proper m _ _ E); reflexivity).
  rewrite Ea in A1. rewrite npow_inv2_qhalf in A1, A2.
  apply (le_trans _ _ _ (norm_vsub_triangle _ (vps_sum coeffs t2 (N + pB)) _)).
  apply (le_trans _ (inject_Q (qhalf N) + inject_Q (qhalf N))).
  { apply le_le_plus_le; [exact A1|]. rewrite norm_vsub_sym. exact A2. }
  rewrite <- archimedean.Qplus. apply archimedean.Qle. lra.
Qed.

Lemma abs_le_sym x : - rad <= x -> x <= rad -> abs x <= rad.
Proof. apply abs_between. Qed.

Lemma sclamp_abs_rad t : abs (sclamp rad t) <= rad.
Proof. apply sclamp_abs, rad_nonneg. Qed.

(* the solver's solution (without the initial value) as a total function: the value at
   the symmetric clamp of t, which is t on [-r, r] (sol_eq) *)
Definition sol t : R^(S d) := sol_value (sclamp rad t) (sclamp_abs_rad t).

Lemma sol_eq t P : in_interval (- rad) rad t -> sol t == sol_value t P.
Proof. intros It. unfold sol. apply solution_proper. apply sclamp_id, It. Qed.

Lemma sol_converges t : in_interval (- rad) rad t -> vconverges_to (vps_sum coeffs t) (sol t).
Proof.
  intros It eps He. destruct (qhalf_small eps He) as [N0 HN]. exists (N0 + pB)%nat. intros N HN'.
  set (P := abs_le_sym t (proj1 It) (proj2 It)).
  pose proof (solution_approx_ge t P N0 N HN') as SA. rewrite npow_inv2_qhalf in SA.
  rewrite (sol_eq t P It). apply (le_trans _ _ _ SA). apply archimedean.Qle. apply HN. lia.
Qed.

Lemma sol_converges_nth j t : (j < S d)%nat -> in_interval (- rad) rad t ->
  converges_to (ps_sum (coeff j) t) ((sol t) \_ j).
Proof.
  intros Hj It eps He. destruct (sol_converges t It eps He) as [N0 HN]. exists N0. intros N HN'.
  apply (le_trans _ _ _ (component_dist _ t N j Hj)), HN, HN'.
Qed.

(* on [-r, r] the derivative of y(t) = y0 + sol t is the limit g of the differentiated
   Taylor series *)
Theorem solution_derivative (g : R -> R^(S d)) :
  (forall t, in_interval (- rad) rad t -> vconverges_to (vps_sum (vps_deriv coeffs) t) (g t)) ->
  is_derivative (fun t => vadd y0 (sol t)) g (- rad) rad.
Proof.
  intros Hg. apply is_derivative_vadd_const.
  apply (ps_derivative coeffs Kb Rc rad).
  - apply (le_trans _ _ _ le_0_1), one_le_two_pow'.
  - apply Rc_nonneg.
  - apply rad_nonneg.
  - apply rad_Rc.
  - apply coeffs_bound.
  - intros x [X0 X1]. apply abs_le_sym; auto.
  - apply sol_converges.
  - exact Hg.
Qed.
End Solver.

(* the value does not depend on the weight 2^k *)
Section Weight.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring WRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma sol_value_weight d (p : (@mpoly R (S d))^(S d)) y0 k k' t H H' :
  sol_value d p y0 k t H == sol_value d p y0 k' t H'.
Proof.
  apply vsub_eq, le_closed. intros eps He.
  setoid_replace (0 + inject_Q eps) with (inject_Q eps) by ring.
  destruct (qhalf_small (eps * Qmake 1 2) ltac:(lra)) as [N HN]. specialize (HN N (Nat.le_refl _)).
  set (m := (N + pB k + pB k')%nat).
  pose proof (solution_approx_ge d p y0 k t H N m ltac:(unfold m; lia)) as A1.
  pose proof (solution_approx_ge d p y0 k' t H' N m ltac:(unfold m; lia)) as A2.
  rewrite npow_inv2_qhalf in A1, A2.
  apply (le_trans _ _ _ (norm_vsub_triangle _ (vps_sum (coeffs d p y0) t m) _)).
  apply (le_trans _ (inject_Q (qhalf N) + inject_Q (qhalf N))).
  { apply le_le_plus_le; [exact A1|]. rewrite norm_vsub_sym. exact A2. }
  rewrite <- archimedean.Qplus. apply archimedean.Qle. lra.
Qed.
End Weight.
