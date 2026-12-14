(* Uniqueness of solutions of y' = p(y): two solutions on [a, b] with the same value at
   a are equal on [a, b].  The proof is constructive:
   - polynomials are Lipschitz on boxes (poly_lip);
   - a function with |f'| <= C on [x, y] satisfies |f y - f x| <= C (y - x) (mean_value);
   - both solutions are bounded on [a, b] (solution_bound);
   - on a subinterval of length h with L h <= 1/2 the difference e of two solutions that
     agree at its start satisfies |e| <= D 2^-n for every n, so e = 0 (local_unique);
   - [a, b] is covered by finitely many such subintervals (solution_unique). *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial.
Require Import derivative polyderivative odesolution psderivative seriesproduct odederivative gluing.

Section Lipschitz.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* x and y lie in the box [-B, B]^n and differ by at most e in every component *)
Definition close {n} (B : Q) (x y : R^n) (e : R) := forall k, (k < n)%nat ->
  abs (tuple_nth k x 0) <= inject_Q B /\ abs (tuple_nth k y 0) <= inject_Q B /\
  abs (tuple_nth k x 0 - tuple_nth k y 0) <= e.

Lemma iq_nonneg q : (0 <= q)%Q -> 0 <= inject_Q q.
Proof. intros. rewrite <- Q0. apply archimedean.Qle. auto. Qed.

Lemma poly_lip n (h : @mpoly R n) (B : Q) : (0 <= B)%Q ->
  { L : Q | (0 <= L)%Q /\ forall x y e, 0 <= e -> close B x y e ->
      abs h.[x] <= inject_Q L /\ abs (h.[x] - h.[y]) <= inject_Q L * e }.
Proof.
  intros HB. revert h. induction n; intros h.
  - exists (qupper (abs h)). split; [apply nat_Q_nonneg|]. intros x y e He _. simpl. split.
    + apply qupper_spec.
    + assert (G : forall u : R, u - u == 0) by (intros; ring). rewrite G, (proj2 (abs_zero 0)) by reflexivity.
      apply mul_pos_pos; [apply iq_nonneg, nat_Q_nonneg|auto].
  - induction h as [|h0 h IHh].
    + exists 0%Q. split; [apply Qle_refl|]. intros x y e He _.
      change (nil : @mpoly R (S n)) with (0 : @mpoly R (S n)). rewrite !zero_poly_eval.
      setoid_replace (0 - 0 : R) with (0 : R) by ring.
      rewrite (proj2 (abs_zero 0)) by reflexivity. rewrite Q0. split; [apply le_refl|].
      setoid_replace (0 * e : R) with (0 : R) by ring. apply le_refl.
    + destruct (IHn h0) as [L0 [L0p HL0]]. destruct IHh as [L1 [L1p HL1]].
      exists (L0 + B * L1 + L1)%Q. split; [nra|]. intros x y e He C.
      destruct (destruct_tuple_cons x) as [x0 [xs Ex]]. destruct (destruct_tuple_cons y) as [y0 [ys Ey]].
      assert (C' : close B xs ys e).
      { intros k K. specialize (C (S k) ltac:(lia)). subst x y. rewrite !tuple_nth_cons_tl in C. exact C. }
      assert (C0 : abs x0 <= inject_Q B /\ abs y0 <= inject_Q B /\ abs (x0 - y0) <= e).
      { specialize (C 0%nat ltac:(lia)). subst x y. rewrite !tuple_nth_cons_hd in C. exact C. }
      destruct C0 as [X0 [Y0 E0]].
      destruct (HL0 xs ys e He C') as [B0 D0]. destruct (HL1 x y e He C) as [B1 D1].
      destruct (HL1 y y e He) as [B1y _].
      { intros k K. destruct (C k K) as [_ [Yk _]]. repeat split; auto.
        setoid_replace (tuple_nth k y 0 - tuple_nth k y 0) with (0 : R) by ring.
        rewrite (proj2 (abs_zero 0)) by reflexivity. exact He. }
      subst x y. rewrite !eval_tuple_cons. rewrite !archimedean.Qplus, !archimedean.Qmult.
      assert (PB : 0 <= inject_Q B) by (apply iq_nonneg; auto).
      assert (P1 : 0 <= inject_Q L1) by (apply iq_nonneg; auto).
      assert (P0 : 0 <= inject_Q L0) by (apply iq_nonneg; auto).
      split.
      * apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_mult.
        setoid_replace (inject_Q L0 + inject_Q B * inject_Q L1 + inject_Q L1)
          with (inject_Q L0 + (inject_Q B * inject_Q L1 + inject_Q L1)) by ring.
        apply le_le_plus_le; auto.
        setoid_replace (inject_Q B * inject_Q L1 + inject_Q L1) with (inject_Q B * inject_Q L1 + inject_Q L1 * 1) by ring.
        apply (le_trans _ (inject_Q B * inject_Q L1 + 0)); [|apply le_le_plus_le; [apply le_refl|apply mul_pos_pos; auto; apply le_0_1]].
        rewrite add0. apply mul_le_le_compat_pos; auto; apply abs_nonneg.
      * set (a0 := eval_tuple h0 xs) in *. set (b0 := eval_tuple h0 ys) in *.
        set (a1 := eval_tuple _ (tuple_cons x0 xs)) in *. set (b1 := eval_tuple _ (tuple_cons y0 ys)) in *.
        setoid_replace (a0 + x0 * a1 - (b0 + y0 * b1))
          with ((a0 - b0) + (x0 * (a1 - b1) + (x0 - y0) * b1)) by ring.
        setoid_replace ((inject_Q L0 + inject_Q B * inject_Q L1 + inject_Q L1) * e)
          with (inject_Q L0 * e + (inject_Q B * (inject_Q L1 * e) + e * inject_Q L1)) by ring.
        apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; auto.
        apply (le_trans _ _ _ (abs_triangle _ _)). rewrite !abs_mult. apply le_le_plus_le.
        -- apply mul_le_le_compat_pos; auto; apply abs_nonneg.
        -- apply mul_le_le_compat_pos; auto; apply abs_nonneg.
Qed.
End Lipschitz.

Section MeanValue.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma abs_le0 u : abs u <= 0 -> u == 0.
Proof. intros U. apply abs_zero. apply le_anti_sym; auto. apply abs_nonneg. Qed.

Lemma sub0_eq u v : u - v == 0 -> u == v.
Proof. intros E. setoid_replace u with ((u - v) + v) by ring. rewrite E. ring. Qed.

(* a differentiable function respects equality *)
Lemma deriv_proper f f' a b (D : is_derivative_real f f' a b) x y :
  in_interval a b x -> in_interval a b y -> x == y -> f x == f y.
Proof.
  intros Ix Iy E.
  assert (Z : y - x == 0) by (rewrite E; ring).
  destruct (D 1%Q ltac:(reflexivity)) as [del [Pd Sd]].
  pose proof (Sd x y Ix Iy) as S.
  rewrite Z, (proj2 (abs_zero 0)) in S by reflexivity.
  specialize (S (iq_nonneg _ (Qlt_le_weak _ _ Pd))).
  setoid_replace (f y - f x - f' x * 0) with (f y - f x) in S by ring.
  setoid_replace (inject_Q 1 * 0) with (0 : R) in S by ring.
  symmetry. apply sub0_eq. apply abs_le0. exact S.
Qed.
(* mean value inequality: |f'| <= C on [x, y] implies |f y - f x| <= C (y - x).
   [x, y] is cut into N pieces of length at most the delta for eps. *)
Lemma mean_value f f' a b (D : is_derivative_real f f' a b) (C x y : R) :
  in_interval a b x -> in_interval a b y -> x <= y ->
  (forall s, in_interval x y s -> abs (f' s) <= C) -> abs (f y - f x) <= C * (y - x).
Proof.
  intros [Ax Xb] [Ay Yb] Xy HC. apply le_closed. intros eps' He'.
  set (U := qupper (y - x)).
  assert (U0 : (0 <= U)%Q) by apply nat_Q_nonneg.
  assert (UU : y - x <= inject_Q U) by apply qupper_spec.
  set (eps := (eps' / (U + 1))%Q).
  assert (Heps : (0 < eps)%Q) by (unfold eps; apply Qlt_shift_div_l; lra).
  destruct (D eps Heps) as [del [Hdel Sdel]].
  destruct (Qarchimedean (U / del)) as [P HP].
  set (N := Pos.to_nat P). set (qN := inject_Z (Z.pos P)).
  assert (qN0 : (0 < qN)%Q) by (unfold qN, Qlt; simpl; lia).
  assert (qNN : qnat N = qN) by (unfold qnat, N, qN; rewrite positive_nat_Z; reflexivity).
  assert (Uq : (U <= del * qN)%Q).
  { assert (E : (U == (U / del) * del)%Q) by (field; lra).
    change (U / del < qN)%Q in HP. set (w := (U / del)%Q) in *. clearbody w. nra. }
  set (q := fun j => (qnat j / qN)%Q).
  assert (q0 : forall j, (0 <= q j)%Q).
  { intros. unfold q. apply Qle_shift_div_l; auto. rewrite Qmult_0_l. apply qnat_nonneg. }
  assert (q1 : forall j, (j <= N)%nat -> (q j <= 1)%Q).
  { intros j J. unfold q. apply Qle_shift_div_r; auto. rewrite Qmult_1_l, <- qNN.
    unfold qnat. rewrite <- Zle_Qle. lia. }
  assert (qS : forall j, (q (S j) == q j + 1 / qN)%Q).
  { intros. unfold q. rewrite qnat_S. field. lra. }
  assert (qNq : (q N == 1)%Q) by (unfold q; rewrite qNN; field; lra).
  assert (qZ : (q 0%nat == 0)%Q) by (unfold q, Qdiv; apply Qmult_0_l).
  set (pt := fun j => x + inject_Q (q j) * (y - x)).
  set (h := inject_Q (1 / qN) * (y - x)).
  assert (YX : 0 <= y - x) by (apply le_sub; auto).
  assert (Ipt : forall j, (j <= N)%nat -> in_interval x y (pt j)).
  { intros j J. split; apply sub_le.
    - unfold pt. setoid_replace (x + inject_Q (q j) * (y - x) - x) with (inject_Q (q j) * (y - x)) by ring.
      apply mul_pos_pos; auto. apply iq_nonneg; auto.
    - unfold pt. setoid_replace (y - (x + inject_Q (q j) * (y - x))) with (inject_Q (1 - q j) * (y - x)).
      + apply mul_pos_pos; auto. apply iq_nonneg. specialize (q1 j J). lra.
      + unfold Qminus. rewrite archimedean.Qplus, archimedean.Qneg, Q1. ring. }
  assert (Iab : forall s, in_interval x y s -> in_interval a b s).
  { intros s [S1 S2]. split; [apply (le_trans _ _ _ Ax S1)|apply (le_trans _ _ _ S2 Yb)]. }
  assert (Step : forall j, pt (S j) - pt j == h).
  { intros. unfold pt, h. rewrite (iq_eq _ _ (qS j)), archimedean.Qplus. ring. }
  assert (Pinv : (0 <= 1 / qN)%Q) by (apply Qle_shift_div_l; auto; rewrite Qmult_0_l; discriminate).
  assert (h0 : 0 <= h) by (apply mul_pos_pos; auto; apply iq_nonneg; auto).
  assert (hdel : h <= inject_Q del).
  { unfold h. apply (le_trans _ (inject_Q (1 / qN) * inject_Q U)).
    - apply mul_le_compat_pos; auto. apply iq_nonneg; auto.
    - rewrite <- archimedean.Qmult. apply iq_le.
      assert (I1 : (1 / qN * qN == 1)%Q) by (field; lra). set (v := (1 / qN)%Q) in *. clearbody v. nra. }
  set (K := C + inject_Q eps).
  assert (Main : forall j, (j <= N)%nat -> abs (f (pt j) - f x) <= K * (inject_Q (q j) * (y - x))).
  { induction j; intros J.
    - assert (E : pt 0%nat == x) by (unfold pt; rewrite (iq_eq _ _ qZ), Q0; ring).
      rewrite (deriv_proper _ _ _ _ D (pt 0%nat) x (Iab _ (Ipt 0%nat J)) (conj Ax Xb) E).
      rewrite (iq_eq _ _ qZ), Q0.
      setoid_replace (f x - f x) with (0 : R) by ring. rewrite (proj2 (abs_zero 0)) by reflexivity.
      setoid_replace (K * (0 * (y - x))) with (0 : R) by ring. apply le_refl.
    - specialize (IHj ltac:(lia)).
      pose proof (Sdel (pt j) (pt (S j)) (Iab _ (Ipt j ltac:(lia))) (Iab _ (Ipt (S j) J))) as Sd.
      rewrite Step, (abs_pos h h0) in Sd. specialize (Sd hdel).
      pose proof (HC (pt j) (Ipt j ltac:(lia))) as Cj.
      rewrite (iq_eq _ _ (qS j)), archimedean.Qplus.
      setoid_replace (K * ((inject_Q (q j) + inject_Q (1 / qN)) * (y - x)))
        with ((inject_Q eps * h + C * h) + K * (inject_Q (q j) * (y - x))) by (unfold K, h; ring).
      setoid_replace (f (pt (S j)) - f x)
        with ((f (pt (S j)) - f (pt j) - f' (pt j) * h + f' (pt j) * h) + (f (pt j) - f x)) by ring.
      apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; auto.
      apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; auto.
      rewrite abs_mult, (abs_pos h h0). rewrite (mulC C). rewrite (mulC (abs (f' (pt j)))).
      apply mul_le_compat_pos; auto. }
  specialize (Main N (Nat.le_refl N)).
  assert (E : pt N == y) by (unfold pt; rewrite (iq_eq _ _ qNq), Q1; ring).
  rewrite (deriv_proper _ _ _ _ D (pt N) y (Iab _ (Ipt N (Nat.le_refl N))) (conj Ay Yb) E) in Main.
  rewrite (iq_eq _ _ qNq), Q1 in Main. apply (le_trans _ _ _ Main). unfold K.
  setoid_replace ((C + inject_Q eps) * (1 * (y - x))) with (C * (y - x) + inject_Q eps * (y - x)) by ring.
  apply le_le_plus_le; [apply le_refl|].
  apply (le_trans _ (inject_Q eps * inject_Q U)); [apply mul_le_compat_pos; auto; apply iq_nonneg; lra|].
  rewrite <- archimedean.Qmult. apply iq_le. unfold eps.
  assert (E1 : (eps' / (U + 1) * (U + 1) == eps')%Q) by (field; lra).
  assert (E2 : (0 < eps' / (U + 1))%Q) by (apply Qlt_shift_div_l; lra).
  set (v := (eps' / (U + 1))%Q) in *. clearbody v. nra.
Qed.
End MeanValue.

(* maxima and minima of finitely many rationals *)
Lemma fold_max_ge (f : nat -> Q) l i : In i l -> (f i <= fold_right Qmax 0 (map f l))%Q.
Proof.
  induction l; simpl; [tauto|]. intros [E|I].
  - subst. apply Q.le_max_l.
  - apply (Qle_trans _ _ _ (IHl I)). apply Q.le_max_r.
Qed.

Lemma fold_max_nonneg (f : nat -> Q) l : (0 <= fold_right Qmax 0 (map f l))%Q.
Proof. induction l; simpl; [apply Qle_refl|]. apply (Qle_trans _ _ _ IHl). apply Q.le_max_r. Qed.

Lemma half_inv l : (0 <= l)%Q -> (l * (1 / (2 * (l + 1))) <= Qmake 1 2)%Q.
Proof.
  intros L. assert (E : (l * (1 / (2 * (l + 1))) == Qmake 1 2 * (l / (l + 1)))%Q) by (field; lra).
  rewrite E. assert (F : (l / (l + 1) <= 1)%Q) by (apply Qle_shift_div_r; lra). lra.
Qed.

Lemma in_seq0 i n : (i < n)%nat -> In i (seq 0 n).
Proof. intros. apply in_seq. lia. Qed.

Section Unique.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Variables (d : nat) (p : (@mpoly R (S d))^(S d)) (a b : R).

(* w solves y' = p(y) on [a, b] *)
Local Notation solves w := (ode_solution (poly_field p) a b w).

Lemma solves_comp w : solves w -> forall i, (i <= d)%nat ->
  is_derivative_real (fun t => tuple_nth i (w t) 0) (fun t => (tuple_nth i p 0).[w t]) a b.
Proof. apply poly_solution. Qed.

(* a common Lipschitz constant of p_0, ..., p_d on the box [-B, B]^(S d) *)
Definition lip (B : Q) : Q :=
  fold_right Qmax 0%Q (map (fun i => proj1_sig (poly_lip _ (tuple_nth i p 0) (Qmax 0 B) (Q.le_max_l 0 B))) (seq 0 (S d))).

Lemma lip_spec B i x y e : (i <= d)%nat -> 0 <= e -> close B x y e ->
  abs (tuple_nth i p 0).[x] <= inject_Q (lip B) /\
  abs ((tuple_nth i p 0).[x] - (tuple_nth i p 0).[y]) <= inject_Q (lip B) * e.
Proof.
  intros Hi He C.
  destruct (poly_lip _ (tuple_nth i p 0) (Qmax 0 B) (Q.le_max_l 0 B)) as [L [L0 HL]] eqn:EL.
  assert (LL : (L <= lip B)%Q).
  { unfold lip. pose proof (fold_max_ge (fun i => proj1_sig (poly_lip _ (tuple_nth i p 0) (Qmax 0 B) (Q.le_max_l 0 B))) (seq 0 (S d)) i (in_seq0 i (S d) ltac:(lia))) as G.
    cbv beta in G. rewrite EL in G. exact G. }
  assert (C' : close (Qmax 0 B) x y e).
  { intros k K. destruct (C k K) as [C1 [C2 C3]]. pose proof (iq_le _ _ (Q.le_max_r 0 B)).
    repeat split; auto; eapply le_trans; eauto. }
  destruct (HL x y e He C') as [B1 B2]. split.
  - apply (le_trans _ _ _ B1). apply iq_le. auto.
  - apply (le_trans _ _ _ B2). rewrite !(mulC _ e). apply mul_le_compat_pos; auto. apply iq_le. auto.
Qed.

Lemma lip_nonneg B : (0 <= lip B)%Q.
Proof. apply fold_max_nonneg. Qed.

(* one delta for eps = 1 and all components of a solution *)
Lemma solves_bound1 w (Dw : solves w) : exists del, (0 < del)%Q /\ forall i, (i <= d)%nat ->
  deriv_bound (fun t => tuple_nth i (w t) 0) (fun t => (tuple_nth i p 0).[w t]) a b 1%Q del.
Proof.
  enough (G : forall n, exists del, (0 < del)%Q /\ forall i, (i < n)%nat -> (i <= d)%nat ->
    deriv_bound (fun t => tuple_nth i (w t) 0) (fun t => (tuple_nth i p 0).[w t]) a b 1%Q del).
  { destruct (G (S d)) as [del [P S]]. exists del. split; auto. intros i Hi. apply S; lia. }
  induction n as [|n [del [P S]]]; [exists 1%Q; split; [reflexivity|intros; lia]|].
  destruct (le_dec n d) as [Hn|Hn].
  - destruct (solves_comp w Dw n Hn 1%Q ltac:(reflexivity)) as [dn [Pn Sn]].
    exists (Qmin del dn). split; [apply Q.min_glb_lt; auto|].
    intros i Hi Hid x y Ix Iy Hxy. destruct (Nat.eq_dec i n) as [->|Ne].
    + apply Sn; auto. apply (le_trans _ _ _ Hxy). apply iq_le, Q.le_min_r.
    + apply S; auto; [lia|]. apply (le_trans _ _ _ Hxy). apply iq_le, Q.le_min_l.
  - exists del. split; auto. intros i Hi Hid. apply S; auto. lia.
Qed.

(* the points a + j del cover [a, b] for some N *)
Lemma cover (del : Q) : (0 < del)%Q -> { N : nat | b <= a + inject_Q (qnat N * del) }.
Proof.
  intros Hd. set (U := qupper (b - a)). destruct (Qarchimedean (U / del)) as [P HP].
  exists (Pos.to_nat P). apply sub_le. apply (le_trans _ (inject_Q U - (b - a))).
  - apply le_sub. apply qupper_spec.
  - setoid_replace (a + inject_Q (qnat (Pos.to_nat P) * del) - b) with (inject_Q (qnat (Pos.to_nat P) * del) - (b - a)) by ring.
    apply le_minus. apply iq_le. unfold qnat. rewrite positive_nat_Z.
    assert (E : (U == (U / del) * del)%Q) by (field; lra).
    change (U / del < inject_Z (Z.pos P))%Q in HP. set (w := (U / del)%Q) in *. clearbody w. nra.
Qed.

Lemma step_point j (del : Q) : (0 <= del)%Q -> a <= a + inject_Q (qnat j * del).
Proof.
  intros. apply sub_le. setoid_replace (a + inject_Q (qnat j * del) - a) with (inject_Q (qnat j * del)) by ring.
  apply iq_nonneg. apply Qmult_le_0_compat; auto. apply qnat_nonneg.
Qed.

Lemma step_next j (del : Q) t : t <= a + inject_Q (qnat (S j) * del) ->
  t - (a + inject_Q (qnat j * del)) <= inject_Q del.
Proof.
  intros T. apply sub_le.
  setoid_replace (inject_Q del - (t - (a + inject_Q (qnat j * del))))
    with (a + inject_Q (qnat (S j) * del) - t).
  - apply le_sub. auto.
  - assert (E : (qnat (S j) * del == qnat j * del + del)%Q) by (rewrite qnat_S; ring).
    rewrite (iq_eq _ _ E), archimedean.Qplus. ring.
Qed.

(* a solution is bounded on [a, b] *)
Lemma solution_bound w (Dw : solves w) :
  exists B : Q, (0 <= B)%Q /\ forall t k, in_interval a b t -> (k <= d)%nat -> abs (tuple_nth k (w t) 0) <= inject_Q B.
Proof.
  destruct (solves_bound1 w Dw) as [del [D0 Dk]].
  set (B0 := fold_right Qmax 0%Q (map (fun k => qupper (abs (tuple_nth k (w a) 0))) (seq 0 (S d)))).
  set (Bs := fix Bs j := match j with O => B0 | S j => (Bs j + (lip (Bs j) + 1) * del)%Q end).
  assert (Bmono : forall j, (Bs j <= Bs (S j))%Q).
  { intros. simpl. pose proof (lip_nonneg (Bs j)). nra. }
  assert (Bnn : forall j, (0 <= Bs j)%Q).
  { induction j; [apply fold_max_nonneg|]. apply (Qle_trans _ _ _ IHj (Bmono j)). }
  assert (Claim : forall j t k, in_interval a b t -> (k <= d)%nat -> t <= a + inject_Q (qnat j * del) ->
            abs (tuple_nth k (w t) 0) <= inject_Q (Bs j)).
  { induction j; intros t k It Hk T.
    - assert (E : t == a).
      { apply le_anti_sym; [|apply It]. setoid_replace a with (a + inject_Q (qnat 0 * del)); auto.
        setoid_replace (qnat 0 * del)%Q with 0%Q by (unfold qnat; simpl; ring). rewrite Q0. ring. }
      assert (Ia : in_interval a b a) by (split; [apply le_refl|apply (le_trans _ _ _ (proj1 It) (proj2 It))]).
      rewrite (deriv_proper _ _ _ _ (solves_comp w Dw k Hk) t a It Ia E).
      apply (le_trans _ _ _ (qupper_spec _)). apply iq_le.
      apply (fold_max_ge (fun k => qupper (abs (tuple_nth k (w a) 0)))). apply in_seq0. lia.
    - apply (le_cases t (a + inject_Q (qnat j * del))).
      + intros T'. apply (le_trans _ _ _ (IHj t k It Hk T')). apply iq_le, Bmono.
      + intros T'. set (s := a + inject_Q (qnat j * del)) in *.
        assert (Is : in_interval a b s) by (split; [apply step_point; lra|apply (le_trans _ _ _ T' (proj2 It))]).
        assert (Ws : forall m, (m <= d)%nat -> abs (tuple_nth m (w s) 0) <= inject_Q (Bs j)).
        { intros m Hm. apply IHj; auto. apply le_refl. }
        assert (TS : 0 <= t - s) by (apply le_sub; auto).
        assert (TD : t - s <= inject_Q del) by (apply step_next; auto).
        pose proof (Dk k Hk s t Is It) as M.
        rewrite (abs_pos _ TS) in M. specialize (M TD).
        destruct (lip_spec (Bs j) k (w s) (w s) 0 Hk (le_refl _)) as [Pk _].
        { intros m Hm. repeat split; try apply Ws; try lia.
          setoid_replace (tuple_nth m (w s) 0 - tuple_nth m (w s) 0) with (0 : R) by ring.
          rewrite (proj2 (abs_zero 0)) by reflexivity. apply le_refl. }
        setoid_replace (tuple_nth k (w t) 0)
          with ((tuple_nth k (w t) 0 - tuple_nth k (w s) 0 - (tuple_nth k p 0).[w s] * (t - s))
                + ((tuple_nth k p 0).[w s] * (t - s) + tuple_nth k (w s) 0)) by ring.
        cbn [Bs]. fold Bs.
        rewrite archimedean.Qplus, archimedean.Qmult, archimedean.Qplus, Q1.
        setoid_replace (inject_Q (Bs j) + (inject_Q (lip (Bs j)) + 1) * inject_Q del)
          with (1 * inject_Q del + (inject_Q (lip (Bs j)) * inject_Q del + inject_Q (Bs j))) by ring.
        apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le.
        * apply (le_trans _ _ _ M). rewrite Q1. apply mul_le_compat_pos; [apply le_0_1|auto].
        * apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; [|apply Ws; auto].
          rewrite abs_mult, (abs_pos _ TS). apply mul_le_le_compat_pos; auto; apply abs_nonneg. }
  destruct (cover del D0) as [N HN]. exists (Bs N). split; auto.
  intros t k It Hk. apply (Claim N); auto. apply (le_trans _ _ _ (proj2 It) HN).
Qed.
Lemma deriv_opp g g' : is_derivative_real g g' a b -> is_derivative_real (fun x => - g x) (fun x => - g' x) a b.
Proof.
  intros Dg eps He. destruct (Dg eps He) as [del [Pd Sd]]. exists del. split; [exact Pd|].
  intros x y Ix Iy Hxy. cbv beta.
  setoid_replace (- g y - - g x - - g' x * (y - x)) with (- (g y - g x - g' x * (y - x))) by ring.
  rewrite abs_opp. exact (Sd x y Ix Iy Hxy).
Qed.

(* the difference of two solutions has the derivative p(y) - p(z) *)
Lemma diff_deriv y z (Dy : solves y) (Dz : solves z) k (Hk : (k <= d)%nat) :
  is_derivative_real (fun t => tuple_nth k (y t) 0 - tuple_nth k (z t) 0)
             (fun t => (tuple_nth k p 0).[y t] - (tuple_nth k p 0).[z t]) a b.
Proof.
  refine (is_derivative_real_ext _ _ _ _ _ _ _ _ (deriv_add _ _ _ _ _ _ (solves_comp y Dy k Hk) (deriv_opp _ _ (solves_comp z Dz k Hk)))); intros; cbv beta; ring.
Qed.

(* two solutions that agree at s and are bounded by B agree on [s, t] if t - s <= h and
   lip B h <= 1/2: by the mean value inequality |y - z| <= 2 B 2^-n for every n *)
Lemma local_unique y z (Dy : solves y) (Dz : solves z) (B h : Q) :
  (0 <= B)%Q -> (0 <= h)%Q -> (lip B * h <= Qmake 1 2)%Q ->
  (forall t k, in_interval a b t -> (k <= d)%nat -> abs (tuple_nth k (y t) 0) <= inject_Q B) ->
  (forall t k, in_interval a b t -> (k <= d)%nat -> abs (tuple_nth k (z t) 0) <= inject_Q B) ->
  forall s t, in_interval a b s -> in_interval a b t -> s <= t -> t - s <= inject_Q h ->
  (forall k, (k <= d)%nat -> tuple_nth k (y s) 0 == tuple_nth k (z s) 0) ->
  forall k, (k <= d)%nat -> abs (tuple_nth k (y t) 0 - tuple_nth k (z t) 0) <= 0.
Proof.
  intros HB Hh Lh By Bz s t Is It St Th Es.
  assert (Iab : forall u, in_interval s t u -> in_interval a b u).
  { intros u [U1 U2]. split; [apply (le_trans _ _ _ (proj1 Is) U1)|apply (le_trans _ _ _ U2 (proj2 It))]. }
  assert (Claim : forall n u k, in_interval s t u -> (k <= d)%nat ->
            abs (tuple_nth k (y u) 0 - tuple_nth k (z u) 0) <= inject_Q (2 * B * qhalf n)).
  { induction n; intros u k Iu Hk.
    - apply (le_trans _ _ _ (abs_sub_le _ _)).
      assert (E : (2 * B * qhalf 0 == B + B)%Q) by (simpl; ring).
      rewrite (iq_eq _ _ E), archimedean.Qplus. apply le_le_plus_le; [apply By|apply Bz]; auto.
    - assert (C0 : (0 <= 2 * B * qhalf n)%Q) by (pose proof (qhalf_nonneg n); apply Qmult_le_0_compat; lra).
      set (C := inject_Q (lip B) * inject_Q (2 * B * qhalf n)).
      assert (HC : forall v, in_interval s u v ->
                abs ((tuple_nth k p 0).[y v] - (tuple_nth k p 0).[z v]) <= C).
      { intros v [V1 V2]. assert (Iv : in_interval s t v) by (split; auto; apply (le_trans _ _ _ V2 (proj2 Iu))).
        apply (lip_spec B k (y v) (z v)); auto; [apply iq_nonneg; auto|].
        intros m Hm. repeat split; [apply By|apply Bz|apply IHn]; auto; lia. }
      pose proof (mean_value _ _ _ _ (diff_deriv y z Dy Dz k Hk) C s u Is (Iab u Iu) (proj1 Iu) HC) as M.
      cbv beta in M. rewrite (Es k Hk) in M.
      setoid_replace (tuple_nth k (y u) 0 - tuple_nth k (z u) 0 - (tuple_nth k (z s) 0 - tuple_nth k (z s) 0))
        with (tuple_nth k (y u) 0 - tuple_nth k (z u) 0) in M by ring.
      apply (le_trans _ _ _ M). apply (le_trans _ (C * inject_Q h)).
      + apply mul_le_compat_pos; [apply mul_pos_pos; apply iq_nonneg; auto; apply lip_nonneg|].
        apply (le_trans _ (t - s)); auto. apply le_minus. apply Iu.
      + unfold C. rewrite <- !archimedean.Qmult. apply iq_le. simpl qhalf.
        pose proof (lip_nonneg B). pose proof (qhalf_nonneg n).
        set (l := lip B) in *. set (q := qhalf n) in *. clearbody l q. nra. }
  intros k Hk. apply le_closed. intros eps He.
  assert (P : (0 < eps / (2 * B + 1))%Q) by (apply Qlt_shift_div_l; lra).
  destruct (qhalf_small _ P) as [N HN]. specialize (HN N (Nat.le_refl N)).
  apply (le_trans _ _ _ (Claim N t k (conj St (le_refl _)) Hk)).
  rewrite addC, add0. apply iq_le.
  assert (E : (eps / (2 * B + 1) * (2 * B + 1) == eps)%Q) by (field; lra).
  set (v := (eps / (2 * B + 1))%Q) in *. clearbody v. pose proof (qhalf_nonneg N). nra.
Qed.

Theorem solution_unique y z (Dy : solves y) (Dz : solves z) :
  (forall k, (k <= d)%nat -> tuple_nth k (y a) 0 == tuple_nth k (z a) 0) ->
  forall t k, in_interval a b t -> (k <= d)%nat -> tuple_nth k (y t) 0 == tuple_nth k (z t) 0.
Proof.
  intros E0.
  destruct (solution_bound y Dy) as [B1 [B1p HB1]]. destruct (solution_bound z Dz) as [B2 [B2p HB2]].
  set (B := Qmax B1 B2).
  assert (By : forall t k, in_interval a b t -> (k <= d)%nat -> abs (tuple_nth k (y t) 0) <= inject_Q B).
  { intros. apply (le_trans _ _ _ (HB1 t k H H0)). apply iq_le, Q.le_max_l. }
  assert (Bz : forall t k, in_interval a b t -> (k <= d)%nat -> abs (tuple_nth k (z t) 0) <= inject_Q B).
  { intros. apply (le_trans _ _ _ (HB2 t k H H0)). apply iq_le, Q.le_max_r. }
  assert (HB : (0 <= B)%Q) by (apply (Qle_trans _ _ _ B1p), Q.le_max_l).
  set (h := (1 / (2 * (lip B + 1)))%Q).
  assert (L0 : (0 <= lip B)%Q) by apply lip_nonneg.
  assert (Hh : (0 < h)%Q) by (unfold h; apply Qlt_shift_div_l; lra).
  assert (Lh : (lip B * h <= Qmake 1 2)%Q).
  { unfold h. apply half_inv. auto. }
  assert (Claim : forall j t k, in_interval a b t -> (k <= d)%nat -> t <= a + inject_Q (qnat j * h) ->
            abs (tuple_nth k (y t) 0 - tuple_nth k (z t) 0) <= 0).
  { induction j; intros t k It Hk T.
    - assert (E : t == a).
      { apply le_anti_sym; [|apply It]. setoid_replace a with (a + inject_Q (qnat 0 * h)); auto.
        setoid_replace (qnat 0 * h)%Q with 0%Q by (unfold qnat; simpl; ring). rewrite Q0. ring. }
      assert (Ia : in_interval a b a) by (split; [apply le_refl|apply (le_trans _ _ _ (proj1 It) (proj2 It))]).
      rewrite (deriv_proper _ _ _ _ (solves_comp y Dy k Hk) t a It Ia E), (deriv_proper _ _ _ _ (solves_comp z Dz k Hk) t a It Ia E), (E0 k Hk).
      setoid_replace (tuple_nth k (z a) 0 - tuple_nth k (z a) 0) with (0 : R) by ring.
      rewrite (proj2 (abs_zero 0)) by reflexivity. apply le_refl.
    - apply (le_cases t (a + inject_Q (qnat j * h))); [intros; apply IHj; auto|].
      intros T'. set (s := a + inject_Q (qnat j * h)) in *.
      assert (Is : in_interval a b s) by (split; [apply step_point; lra|apply (le_trans _ _ _ T' (proj2 It))]).
      apply (local_unique y z Dy Dz B h HB (Qlt_le_weak _ _ Hh) Lh By Bz s t Is It T'); auto.
      + apply step_next. auto.
      + intros m Hm. apply sub0_eq, abs_le0. apply IHj; auto. apply le_refl. }
  destruct (cover h Hh) as [N HN]. intros t k It Hk.
  apply sub0_eq, abs_le0. apply (Claim N); auto. apply (le_trans _ _ _ (proj2 It) HN).
Qed.
End Unique.

(* uniqueness from the right end: reflect time, t -> -t, which turns y' = p(y) into
   y' = -p(y) *)
Section Backward.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma le_opp u v : u <= v -> - v <= - u.
Proof.
  intros U. setoid_replace (- v) with (u + (- u - v)) by ring.
  setoid_replace (- u) with (v + (- u - v)) at 2 by ring. apply le_plus_compat. auto.
Qed.

Lemma deriv_reflect g g' a b : is_derivative_real g g' a b -> is_derivative_real (fun t => g (- t)) (fun t => - g' (- t)) (- b) (- a).
Proof.
  intros D eps He. destruct (D eps He) as [del [Pd Sd]]. exists del. split; [exact Pd|].
  intros x y [X0 X1] [Y0 Y1] Hxy. cbv beta.
  assert (I : forall u, - b <= u -> u <= - a -> in_interval a b (- u)).
  { intros u U0 U1. split.
    - setoid_replace a with (- - a) by ring. apply le_opp. auto.
    - setoid_replace b with (- - b) by ring. apply le_opp. auto. }
  assert (E : - y - - x == - (y - x)) by ring.
  pose proof (Sd (- x) (- y) (I x X0 X1) (I y Y0 Y1)) as S.
  rewrite E, abs_opp in S. specialize (S Hxy).
  setoid_replace (g (- y) - g (- x) - - g' (- x) * (y - x)) with (g (- y) - g (- x) - g' (- x) * - (y - x)) by ring.
  exact S.
Qed.

Variables (d : nat) (p : (@mpoly R (S d))^(S d)).

(* the vector field -p *)
Definition neg_field : (@mpoly R (S d))^(S d) :=
  proj1_sig (seq_to_tuple (def := 0) (fun i => const_to_mpoly (S d) (0 - 1) * tuple_nth i p 0) (S d)).

Lemma neg_field_eval i x : (i <= d)%nat -> (tuple_nth i neg_field 0).[x] == - (tuple_nth i p 0).[x].
Proof.
  intros Hi. unfold neg_field. destruct seq_to_tuple as [q Hq]. cbn [proj1_sig]. rewrite Hq by lia.
  rewrite mpoly_mul_spec, const_to_mpoly_eval.
  assert (G : forall u : R, (0 - 1) * u == - u) by (intros; ring). apply G.
Qed.

Lemma solves_reflect a b w : ode_solution (poly_field p) a b w ->
  ode_solution (poly_field neg_field) (- b) (- a) (fun t => w (- t)).
Proof.
  intros Dw. apply poly_solution. intros i Hi.
  refine (is_derivative_real_ext _ _ _ _ _ _ _ _ (deriv_reflect _ _ _ _ (proj1 (poly_solution p a b w) Dw i Hi))).
  - intros. reflexivity.
  - intros. cbv beta. rewrite neg_field_eval; auto. reflexivity.
Qed.

(* two solutions that agree at b agree on [a, b] *)
Theorem solution_unique_back a b y z (Dy : ode_solution (poly_field p) a b y) (Dz : ode_solution (poly_field p) a b z) :
  (forall k, (k <= d)%nat -> tuple_nth k (y b) 0 == tuple_nth k (z b) 0) ->
  forall t k, in_interval a b t -> (k <= d)%nat -> tuple_nth k (y t) 0 == tuple_nth k (z t) 0.
Proof.
  intros Eb t k It Hk.
  assert (Ib : in_interval a b b) by (split; [apply (le_trans _ _ _ (proj1 It) (proj2 It))|apply le_refl]).
  assert (Ir : forall u, in_interval a b u -> in_interval a b (- - u)).
  { intros u [U0 U1]. split; setoid_replace (- - u) with u by ring; auto. }
  assert (Ib' : in_interval (- b) (- a) (- b)) by (split; [apply le_refl|apply le_opp, (le_trans _ _ _ (proj1 It) (proj2 It))]).
  assert (It' : in_interval (- b) (- a) (- t)) by (split; apply le_opp; apply It).
  pose proof (solution_unique d neg_field (- b) (- a) _ _ (solves_reflect a b y Dy) (solves_reflect a b z Dz)) as U.
  cbv beta in U.
  assert (E : forall u w (Dw : ode_solution (poly_field p) a b w), in_interval a b u -> tuple_nth k (w (- - u)) 0 == tuple_nth k (w u) 0).
  { intros u w Dw Iu. apply (deriv_proper _ _ _ _ (proj1 (is_derivative_components _ _ _ _) Dw k ltac:(lia))); auto. ring. }
  rewrite <- (E t y Dy It), <- (E t z Dz It). apply U; auto.
  intros m Hm. rewrite (deriv_proper _ _ _ _ (proj1 (is_derivative_components _ _ _ _) Dy m ltac:(lia)) (- - b) b (Ir b Ib) Ib) by ring.
  rewrite (deriv_proper _ _ _ _ (proj1 (is_derivative_components _ _ _ _) Dz m ltac:(lia)) (- - b) b (Ir b Ib) Ib) by ring. auto.
Qed.
End Backward.
