(* Uniqueness of solutions of y' = F(y) on a normed space E for a field F that is
   bounded and Lipschitz on every ball |x| <= B (box_lipschitz): two solutions on [a, b]
   with the same value at a are equal on [a, b] (ode_unique), and the same from b
   (ode_unique_back).  For time in a normed algebra K acting on E, two solutions on D agree
   along every segment in D from a point where they agree (ode_unique_segment).  Polynomial
   fields on E^(d+1) for a normed algebra E are an instance (poly_field_lip,
   solution_unique, solution_unique_segment).  The proof is constructive:
   - a function with |f'| <= C on [x, y] satisfies |f y - f x| <= C (y - x) (mean_value);
   - both solutions are bounded on [a, b] (solution_bound);
   - on a subinterval of length h with L h <= 1/2 the difference e of two solutions that
     agree at its start satisfies |e| <= D 2^-n for every n, so e = 0 (local_unique);
   - [a, b] is covered by finitely many such subintervals (ode_unique);
   - polynomials over a normed algebra are Lipschitz on boxes (poly_lip). *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial normedspace normedalgebra.
Require Import derivative odesolution psderivative seriesproduct qpower realpowers intervalproj gluing.

Section Lipschitz.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma iq_nonneg q : (0 <= q)%Q -> 0 <= inject_Q q.
Proof. intros. rewrite <- Q0. apply archimedean.Qle. auto. Qed.

(* polynomials over a normed algebra E *)
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

(* x and y lie in the box |x_k|, |y_k| <= B and differ by at most e in every component *)
Definition comp_close {n} (B : Q) (x y : E^n) (e : R) := forall k, (k < n)%nat ->
  `|tuple_nth k x 0| <= inject_Q B /\ `|tuple_nth k y 0| <= inject_Q B /\
  `|vsub (tuple_nth k x 0) (tuple_nth k y 0)| <= e.

Lemma poly_lip n (h : @mpoly E n) (B : Q) : (0 <= B)%Q ->
  { L : Q | (0 <= L)%Q /\ forall x y e, 0 <= e -> comp_close B x y e ->
      `|h.[x]| <= inject_Q L /\ `|vsub h.[x] h.[y]| <= inject_Q L * e }.
Proof.
  intros HB. revert h. induction n; intros h.
  - exists (qupper (`|h|)). split; [apply nat_Q_nonneg|]. intros x y e He _. simpl. split.
    + apply qupper_spec.
    + rewrite vsub_diag, norm_vzero. apply mul_pos_pos; [apply iq_nonneg, nat_Q_nonneg|auto].
  - induction h as [|h0 h IHh].
    + exists 0%Q. split; [apply Qle_refl|]. intros x y e He _.
      change (nil : @mpoly E (S n)) with (0 : @mpoly E (S n)). rewrite !zero_poly_eval, vsub_diag, norm_vzero, alg_zero, norm_vzero, Q0.
      split; [apply le_refl|]. setoid_replace (0 * e : R) with (0 : R) by ring. apply le_refl.
    + destruct (IHn h0) as [L0 [L0p HL0]]. destruct IHh as [L1 [L1p HL1]].
      exists (L0 + B * L1 + L1)%Q. split; [nra|]. intros x y e He C.
      destruct (destruct_tuple_cons x) as [x0 [xs Ex]]. destruct (destruct_tuple_cons y) as [y0 [ys Ey]].
      assert (C' : comp_close B xs ys e).
      { intros k K. specialize (C (S k) ltac:(lia)). subst x y. rewrite !tuple_nth_cons_tl in C. exact C. }
      assert (C0 : `|x0| <= inject_Q B /\ `|y0| <= inject_Q B /\ `|vsub x0 y0| <= e).
      { specialize (C 0%nat ltac:(lia)). subst x y. rewrite !tuple_nth_cons_hd in C. exact C. }
      destruct C0 as [X0 [Y0 E0]].
      destruct (HL0 xs ys e He C') as [B0 D0]. destruct (HL1 x y e He C) as [B1 D1].
      destruct (HL1 y y e He) as [B1y _].
      { intros k K. destruct (C k K) as [_ [Yk _]]. repeat split; auto.
        rewrite vsub_diag, norm_vzero. exact He. }
      subst x y. rewrite !eval_tuple_cons. rewrite !archimedean.Qplus, !archimedean.Qmult.
      assert (PB : 0 <= inject_Q B) by (apply iq_nonneg; auto).
      assert (P1 : 0 <= inject_Q L1) by (apply iq_nonneg; auto).
      assert (P0 : 0 <= inject_Q L0) by (apply iq_nonneg; auto).
      split.
      * rewrite alg_add. apply (le_trans _ _ _ (norm_triangle _ _)). apply (le_trans _ (`|eval_tuple h0 xs| + `|x0| * `|eval_tuple (h : mpoly (S n)) (tuple_cons x0 xs)|)).
        { apply le_le_plus_le; [apply le_refl|apply norm_mul]. }
        setoid_replace (inject_Q L0 + inject_Q B * inject_Q L1 + inject_Q L1)
          with (inject_Q L0 + (inject_Q B * inject_Q L1 + inject_Q L1)) by ring.
        apply le_le_plus_le; auto.
        setoid_replace (inject_Q B * inject_Q L1 + inject_Q L1) with (inject_Q B * inject_Q L1 + inject_Q L1 * 1) by ring.
        apply (le_trans _ (inject_Q B * inject_Q L1 + 0)); [|apply le_le_plus_le; [apply le_refl|apply mul_pos_pos; auto; apply le_0_1]].
        rewrite add0. apply mul_le_le_compat_pos; auto; apply norm_nonneg.
      * set (a0 := eval_tuple h0 xs) in *. set (b0 := eval_tuple h0 ys) in *.
        set (a1 := eval_tuple _ (tuple_cons x0 xs)) in *. set (b1 := eval_tuple _ (tuple_cons y0 ys)) in *.
        (* a0 + x0 a1 - (b0 + y0 b1) = (a0 - b0) + x0 (a1 - b1) + (x0 - y0) b1 *)
        assert (Eq : vsub (a0 + x0 * a1) (b0 + y0 * b1) == vadd (vsub a0 b0) (vadd (x0 * vsub a1 b1) (vsub x0 y0 * b1))).
        { rewrite !alg_add, vsub_vadd, (vsub_split (x0 * a1) (x0 * b1) (y0 * b1)), mul_vsub_r, (mulC (vsub x0 y0)), mul_vsub_r, !(mulC b1).
          reflexivity. }
        rewrite Eq.
        setoid_replace ((inject_Q L0 + inject_Q B * inject_Q L1 + inject_Q L1) * e)
          with (inject_Q L0 * e + (inject_Q B * (inject_Q L1 * e) + e * inject_Q L1)) by ring.
        apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le; auto.
        apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le.
        -- apply (le_trans _ _ _ (norm_mul _ _)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
        -- apply (le_trans _ _ _ (norm_mul _ _)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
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

Section General.
Context {E} `{NormedSpace (CR := CR) E}.

(* mean value inequality: |f'| <= C on [x, y] implies |f y - f x| <= C (y - x).
   [x, y] is cut into N pieces of length at most the delta for eps. *)
Lemma mean_value (f f' : R -> E) a b (D : is_derivative f f' a b) (C x y : R) :
  in_interval a b x -> in_interval a b y -> x <= y ->
  (forall s, in_interval x y s -> `|f' s| <= C) -> `|vsub (f y) (f x)| <= C * (y - x).
Proof.
  intros [Ax Xb] [Ay Yb] Xy HC. apply le_closed. intros eps' He'.
  set (U := qupper (y - x)).
  assert (U0 : (0 <= U)%Q) by apply nat_Q_nonneg.
  assert (UU : y - x <= inject_Q U) by apply qupper_spec.
  set (eps := (eps' / (U + 1))%Q).
  assert (Heps : (0 < eps)%Q) by (unfold eps; apply Qlt_shift_div_l; lra).
  destruct (D eps Heps) as [del [Hdel Sdel]]. real_bound Sdel.
  destruct (Qarchimedean (U / del)) as [P HP].
  set (N := Pos.to_nat P). set (qN := inject_Z (Z.pos P)).
  assert (qN0 : (0 < qN)%Q) by (unfold qN, Qlt; simpl; lia).
  assert (qNN : qnat N = qN) by (unfold qnat, N, qN; rewrite positive_nat_Z; reflexivity).
  assert (Uq : (U <= del * qN)%Q).
  { assert (Eq : (U == (U / del) * del)%Q) by (field; lra).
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
  assert (YX : 0 <= y - x) by (apply sub_nonneg; auto).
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
    - rewrite <- archimedean.Qmult. apply archimedean.Qle.
      assert (I1 : (1 / qN * qN == 1)%Q) by (field; lra). set (v := (1 / qN)%Q) in *. clearbody v. nra. }
  set (K := C + inject_Q eps).
  assert (Main : forall j, (j <= N)%nat -> `|vsub (f (pt j)) (f x)| <= K * (inject_Q (q j) * (y - x))).
  { induction j; intros J.
    - assert (Eq : pt 0%nat == x) by (unfold pt; rewrite (iq_eq _ _ qZ), Q0; ring).
      rewrite (deriv_proper _ _ _ _ D (pt 0%nat) x (Iab _ (Ipt 0%nat J)) (conj Ax Xb) Eq).
      rewrite (iq_eq _ _ qZ), Q0.
      rewrite vsub_diag, norm_vzero.
      setoid_replace (K * (0 * (y - x))) with (0 : R) by ring. apply le_refl.
    - specialize (IHj ltac:(lia)).
      pose proof (Sdel (pt j) (pt (S j)) (Iab _ (Ipt j ltac:(lia))) (Iab _ (Ipt (S j) J))) as Sd.
      rewrite Step, (abs_pos h h0) in Sd. specialize (Sd hdel).
      pose proof (HC (pt j) (Ipt j ltac:(lia))) as Cj.
      rewrite (iq_eq _ _ (qS j)), archimedean.Qplus.
      setoid_replace (K * ((inject_Q (q j) + inject_Q (1 / qN)) * (y - x)))
        with ((inject_Q eps * h + C * h) + K * (inject_Q (q j) * (y - x))) by (unfold K, h; ring).
      apply (le_trans _ _ _ (norm_vsub_triangle _ (f (pt j)) _)). apply le_le_plus_le; auto.
      rewrite (vadd_vsub (vsub (f (pt (S j))) (f (pt j))) (vscale h (f' (pt j)))).
      apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le; auto.
      rewrite norm_scale, (abs_pos h h0), (mulC C). apply mul_le_compat_pos; auto. }
  specialize (Main N (Nat.le_refl N)).
  assert (Eq : pt N == y) by (unfold pt; rewrite (iq_eq _ _ qNq), Q1; ring).
  rewrite (deriv_proper _ _ _ _ D (pt N) y (Iab _ (Ipt N (Nat.le_refl N))) (conj Ay Yb) Eq) in Main.
  rewrite (iq_eq _ _ qNq), Q1 in Main. apply (le_trans _ _ _ Main). unfold K.
  setoid_replace ((C + inject_Q eps) * (1 * (y - x))) with (C * (y - x) + inject_Q eps * (y - x)) by ring.
  apply le_le_plus_le; [apply le_refl|].
  apply (le_trans _ (inject_Q eps * inject_Q U)); [apply mul_le_compat_pos; auto; apply iq_nonneg; lra|].
  rewrite <- archimedean.Qmult. apply archimedean.Qle. unfold eps.
  assert (E1 : (eps' / (U + 1) * (U + 1) == eps')%Q) by (field; lra).
  assert (E2 : (0 < eps' / (U + 1))%Q) by (apply Qlt_shift_div_l; lra).
  set (v := (eps' / (U + 1))%Q) in *. clearbody v. nra.
Qed.
End General.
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
Context {E} `{NormedSpace (CR := CR) E}.

(* x and y lie in the ball |x| <= B and are at distance at most e *)
Definition close (B : Q) (x y : E) (e : R) := `|x| <= inject_Q B /\ `|y| <= inject_Q B /\ `|vsub x y| <= e.

(* F is bounded by L on the ball |x| <= B and Lipschitz there with constant L *)
Definition box_lipschitz (F : E -> E) (B L : Q) := (0 <= L)%Q /\
  forall x y e, 0 <= e -> close B x y e -> `|F x| <= inject_Q L /\ `|vsub (F x) (F y)| <= inject_Q L * e.

(* the field F, bounded and Lipschitz on every ball *)
Variable F : E -> E.
Variable F_lip : forall B : Q, (0 <= B)%Q -> { L : Q | box_lipschitz F B L }.
Variables (a b : R).

(* w solves y' = F(y) on [a, b] *)
Local Notation solves w := (ode_solution F a b w).

(* the constant of F on the ball |x| <= B *)
Definition lip (B : Q) : Q := proj1_sig (F_lip (Qmax 0 B) (Q.le_max_l 0 B)).

Lemma lip_spec B x y e : 0 <= e -> close B x y e ->
  `|F x| <= inject_Q (lip B) /\ `|vsub (F x) (F y)| <= inject_Q (lip B) * e.
Proof.
  intros He [Cx [Cy Cxy]]. unfold lip. destruct (F_lip (Qmax 0 B) (Q.le_max_l 0 B)) as [L [L0 HL]]. cbn [proj1_sig].
  pose proof (archimedean.Qle _ _ (Q.le_max_r 0 B)) as M.
  apply HL; [exact He|]. repeat split; auto; eapply le_trans; eauto.
Qed.

Lemma lip_nonneg B : (0 <= lip B)%Q.
Proof. unfold lip. destruct (F_lip (Qmax 0 B) (Q.le_max_l 0 B)) as [L [L0 HL]]. exact L0. Qed.

(* the points a + j del cover [a, b] for some N *)
Lemma cover (del : Q) : (0 < del)%Q -> { N : nat | b <= a + inject_Q (qnat N * del) }.
Proof.
  intros Hd. set (U := qupper (b - a)). destruct (Qarchimedean (U / del)) as [P HP].
  exists (Pos.to_nat P). apply sub_le. apply (le_trans _ (inject_Q U - (b - a))).
  - apply sub_nonneg. apply qupper_spec.
  - setoid_replace (a + inject_Q (qnat (Pos.to_nat P) * del) - b) with (inject_Q (qnat (Pos.to_nat P) * del) - (b - a)) by ring.
    apply le_plus_compat. apply archimedean.Qle. unfold qnat. rewrite positive_nat_Z.
    assert (Eu : (U == (U / del) * del)%Q) by (field; lra).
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
  - apply sub_nonneg. auto.
  - assert (Eq : (qnat (S j) * del == qnat j * del + del)%Q) by (rewrite qnat_S; ring).
    rewrite (iq_eq _ _ Eq), archimedean.Qplus. ring.
Qed.

Lemma start_point (del : Q) t : in_interval a b t -> t <= a + inject_Q (qnat 0 * del) -> t == a.
Proof.
  intros It T. apply le_anti_sym; [|apply It]. setoid_replace a with (a + inject_Q (qnat 0 * del)); auto.
  setoid_replace (qnat 0 * del)%Q with 0%Q by (unfold qnat; simpl; ring). rewrite Q0. ring.
Qed.

(* a solution is bounded on [a, b] *)
Lemma solution_bound w (Dw : solves w) :
  exists B : Q, (0 <= B)%Q /\ forall t, in_interval a b t -> `|w t| <= inject_Q B.
Proof.
  destruct (Dw 1%Q ltac:(reflexivity)) as [del [D0 Dk]]. real_bound Dk.
  set (B0 := qupper `|w a|).
  set (Bs := fix Bs j := match j with O => B0 | S j => (Bs j + (lip (Bs j) + 1) * del)%Q end).
  assert (Bmono : forall j, (Bs j <= Bs (S j))%Q).
  { intros. simpl. pose proof (lip_nonneg (Bs j)). nra. }
  assert (Bnn : forall j, (0 <= Bs j)%Q).
  { induction j; [apply nat_Q_nonneg|]. apply (Qle_trans _ _ _ IHj (Bmono j)). }
  assert (Claim : forall j t, in_interval a b t -> t <= a + inject_Q (qnat j * del) -> `|w t| <= inject_Q (Bs j)).
  { induction j; intros t It T.
    - assert (Ia : in_interval a b a) by (split; [apply le_refl|apply (le_trans _ _ _ (proj1 It) (proj2 It))]).
      rewrite (deriv_proper _ _ _ _ Dw t a It Ia (start_point del t It T)). apply qupper_spec.
    - apply (le_cases t (a + inject_Q (qnat j * del))).
      + intros T'. apply (le_trans _ _ _ (IHj t It T')). apply archimedean.Qle, Bmono.
      + intros T'. set (s := a + inject_Q (qnat j * del)) in *.
        assert (Is : in_interval a b s) by (split; [apply step_point; lra|apply (le_trans _ _ _ T' (proj2 It))]).
        assert (Ws : `|w s| <= inject_Q (Bs j)) by (apply IHj; auto; apply le_refl).
        assert (TS : 0 <= t - s) by (apply sub_nonneg; auto).
        assert (TD : t - s <= inject_Q del) by (apply step_next; auto).
        pose proof (Dk s t Is It ltac:(rewrite (abs_pos _ TS); exact TD)) as M. rewrite (abs_pos _ TS) in M.
        destruct (lip_spec (Bs j) (w s) (w s) 0 (le_refl _)) as [Pk _].
        { repeat split; auto. rewrite vsub_diag, norm_vzero. apply le_refl. }
        rewrite (vadd_vsub (w t) (w s)), (vadd_vsub (vsub (w t) (w s)) (vscale (t - s) (F (w s)))).
        cbn [Bs]. fold Bs.
        rewrite archimedean.Qplus, archimedean.Qmult, archimedean.Qplus, Q1.
        setoid_replace (inject_Q (Bs j) + (inject_Q (lip (Bs j)) + 1) * inject_Q del)
          with (1 * inject_Q del + inject_Q (lip (Bs j)) * inject_Q del + inject_Q (Bs j)) by ring.
        apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le; [|exact Ws].
        apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le.
        * apply (le_trans _ _ _ M). rewrite Q1. apply mul_le_compat_pos; [apply le_0_1|auto].
        * rewrite norm_scale, (abs_pos _ TS), (mulC (t - s)).
          apply mul_le_le_compat_pos; auto; apply norm_nonneg. }
  destruct (cover del D0) as [N HN]. exists (Bs N). split; auto.
  intros t It. apply (Claim N); auto. apply (le_trans _ _ _ (proj2 It) HN).
Qed.

(* two solutions that agree at s and are bounded by B agree on [s, t] if t - s <= h and
   lip B h <= 1/2: by the mean value inequality |y - z| <= 2 B 2^-n for every n *)
Lemma local_unique y z (Dy : solves y) (Dz : solves z) (B h : Q) :
  (0 <= B)%Q -> (0 <= h)%Q -> (lip B * h <= Qmake 1 2)%Q ->
  (forall t, in_interval a b t -> `|y t| <= inject_Q B) ->
  (forall t, in_interval a b t -> `|z t| <= inject_Q B) ->
  forall s t, in_interval a b s -> in_interval a b t -> s <= t -> t - s <= inject_Q h ->
  y s == z s -> `|vsub (y t) (z t)| <= 0.
Proof.
  intros HB Hh Lh By Bz s t Is It St Th Es.
  assert (Iab : forall u, in_interval s t u -> in_interval a b u).
  { intros u [U1 U2]. split; [apply (le_trans _ _ _ (proj1 Is) U1)|apply (le_trans _ _ _ U2 (proj2 It))]. }
  assert (Claim : forall n u, in_interval s t u -> `|vsub (y u) (z u)| <= inject_Q (2 * B * qhalf n)).
  { induction n; intros u Iu.
    - apply (le_trans _ _ _ (norm_vsub_le _ _)).
      assert (Eq : (2 * B * qhalf 0 == B + B)%Q) by (simpl; ring).
      rewrite (iq_eq _ _ Eq), archimedean.Qplus. apply le_le_plus_le; [apply By|apply Bz]; auto.
    - assert (C0 : (0 <= 2 * B * qhalf n)%Q) by (pose proof (qhalf_nonneg n); apply Qmult_le_0_compat; lra).
      set (C := inject_Q (lip B) * inject_Q (2 * B * qhalf n)).
      assert (HC : forall v, in_interval s u v -> `|vsub (F (y v)) (F (z v))| <= C).
      { intros v [V1 V2]. assert (Iv : in_interval s t v) by (split; auto; apply (le_trans _ _ _ V2 (proj2 Iu))).
        refine (proj2 (lip_spec B (y v) (z v) _ _ _)); [apply iq_nonneg; auto|].
        repeat split; [apply By|apply Bz|apply IHn]; auto. }
      pose proof (mean_value _ _ _ _ (deriv_vsub _ _ _ _ _ Dy Dz) C s u Is (Iab u Iu) (proj1 Iu) HC) as M.
      cbv beta in M. rewrite Es, vsub_diag, vsub_vzero in M.
      apply (le_trans _ _ _ M). apply (le_trans _ (C * inject_Q h)).
      + apply mul_le_compat_pos; [apply mul_pos_pos; apply iq_nonneg; auto; apply lip_nonneg|].
        apply (le_trans _ (t - s)); auto. apply le_plus_compat. apply Iu.
      + unfold C. rewrite <- !archimedean.Qmult. apply archimedean.Qle. simpl qhalf.
        pose proof (lip_nonneg B). pose proof (qhalf_nonneg n).
        set (l := lip B) in *. set (q := qhalf n) in *. clearbody l q. nra. }
  apply le_closed. intros eps He.
  assert (P : (0 < eps / (2 * B + 1))%Q) by (apply Qlt_shift_div_l; lra).
  destruct (qhalf_small _ P) as [N HN]. specialize (HN N (Nat.le_refl N)).
  apply (le_trans _ _ _ (Claim N t (conj St (le_refl _)))).
  rewrite addC, add0. apply archimedean.Qle.
  assert (Eq : (eps / (2 * B + 1) * (2 * B + 1) == eps)%Q) by (field; lra).
  set (v := (eps / (2 * B + 1))%Q) in *. clearbody v. pose proof (qhalf_nonneg N). nra.
Qed.

Theorem ode_unique y z (Dy : solves y) (Dz : solves z) :
  y a == z a -> forall t, in_interval a b t -> y t == z t.
Proof.
  intros E0.
  destruct (solution_bound y Dy) as [B1 [B1p HB1]]. destruct (solution_bound z Dz) as [B2 [B2p HB2]].
  set (B := Qmax B1 B2).
  assert (By : forall t, in_interval a b t -> `|y t| <= inject_Q B).
  { intros t It. apply (le_trans _ _ _ (HB1 t It)). apply archimedean.Qle, Q.le_max_l. }
  assert (Bz : forall t, in_interval a b t -> `|z t| <= inject_Q B).
  { intros t It. apply (le_trans _ _ _ (HB2 t It)). apply archimedean.Qle, Q.le_max_r. }
  assert (HB : (0 <= B)%Q) by (apply (Qle_trans _ _ _ B1p), Q.le_max_l).
  set (h := (1 / (2 * (lip B + 1)))%Q).
  assert (L0 : (0 <= lip B)%Q) by apply lip_nonneg.
  assert (Hh : (0 < h)%Q) by (unfold h; apply Qlt_shift_div_l; lra).
  assert (Lh : (lip B * h <= Qmake 1 2)%Q) by (unfold h; apply half_inv; auto).
  assert (Claim : forall j t, in_interval a b t -> t <= a + inject_Q (qnat j * h) -> `|vsub (y t) (z t)| <= 0).
  { induction j; intros t It T.
    - assert (Ia : in_interval a b a) by (split; [apply le_refl|apply (le_trans _ _ _ (proj1 It) (proj2 It))]).
      pose proof (start_point h t It T) as Ea.
      rewrite (deriv_proper _ _ _ _ Dy t a It Ia Ea), (deriv_proper _ _ _ _ Dz t a It Ia Ea), E0, vsub_diag, norm_vzero.
      apply le_refl.
    - apply (le_cases t (a + inject_Q (qnat j * h))); [intros; apply IHj; auto|].
      intros T'. set (s := a + inject_Q (qnat j * h)) in *.
      assert (Is : in_interval a b s) by (split; [apply step_point; lra|apply (le_trans _ _ _ T' (proj2 It))]).
      apply (local_unique y z Dy Dz B h HB (Qlt_le_weak _ _ Hh) Lh By Bz s t Is It T'); auto.
      + apply step_next. auto.
      + apply vsub_eq. apply IHj; auto. apply le_refl. }
  destruct (cover h Hh) as [N HN]. intros t It.
  apply vsub_eq. apply (Claim N); auto. apply (le_trans _ _ _ (proj2 It) HN).
Qed.
End Unique.

(* uniqueness from the right end: reflect time, t -> -t, which turns y' = F(y) into
   y' = -F(y) *)
Section Backward.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E} `{NormedSpace (CR := CR) E}.

Lemma deriv_reflect (g g' : R -> E) a b : is_derivative g g' a b ->
  is_derivative (fun t => g (- t)) (fun t => vopp (g' (- t))) (- b) (- a).
Proof.
  intros D. refine (is_derivative_on_mono _ _ _ _ _ (deriv_reflect_on _ g g' D)).
  intros u [U0 U1]. split.
  - setoid_replace a with (- - a) by ring. apply le_opp. auto.
  - setoid_replace b with (- - b) by ring. apply le_opp. auto.
Qed.

Variable F : E -> E.
Variable F_lip : forall B : Q, (0 <= B)%Q -> { L : Q | box_lipschitz F B L }.

(* the field -F *)
Definition neg_field (x : E) : E := vopp (F x).

Lemma neg_field_lip B : (0 <= B)%Q -> { L : Q | box_lipschitz neg_field B L }.
Proof.
  intros HB. destruct (F_lip B HB) as [L [L0 HL]]. exists L. split; [exact L0|].
  intros x y e He C. destruct (HL x y e He C) as [B1 B2]. unfold neg_field.
  rewrite norm_vopp, vsub_vopp, norm_vopp. split; auto.
Qed.

Lemma solves_reflect a b w : ode_solution F a b w -> ode_solution neg_field (- b) (- a) (fun t => w (- t)).
Proof. intros Dw. exact (deriv_reflect _ _ _ _ Dw). Qed.

(* two solutions that agree at b agree on [a, b] *)
Theorem ode_unique_back a b y z (Dy : ode_solution F a b y) (Dz : ode_solution F a b z) :
  y b == z b -> forall t, in_interval a b t -> y t == z t.
Proof.
  intros Eb t It.
  assert (Ib : in_interval a b b) by (split; [apply (le_trans _ _ _ (proj1 It) (proj2 It))|apply le_refl]).
  assert (Ir : forall u, in_interval a b u -> in_interval a b (- - u)).
  { intros u [U0 U1]. split; setoid_replace (- - u) with u by ring; auto. }
  assert (Ib' : in_interval (- b) (- a) (- b)) by (split; [apply le_refl|apply le_opp, (le_trans _ _ _ (proj1 It) (proj2 It))]).
  assert (It' : in_interval (- b) (- a) (- t)) by (split; apply le_opp; apply It).
  pose proof (ode_unique neg_field neg_field_lip (- b) (- a) _ _ (solves_reflect a b y Dy) (solves_reflect a b z Dz)) as U.
  cbv beta in U.
  assert (Ew : forall u w (Dw : ode_solution F a b w), in_interval a b u -> w (- - u) == w u).
  { intros u w Dw Iu. apply (deriv_proper _ _ _ _ Dw); auto. ring. }
  rewrite <- (Ew t y Dy It), <- (Ew t z Dz It). apply U; auto.
  rewrite (Ew b y Dy Ib), (Ew b z Dz Ib). exact Eb.
Qed.
End Backward.

(* Time in a normed algebra K acting on E: two solutions on D agree along every segment
   [t0, t] in D starting where they agree.  Along the segment, s |-> y(t0 + s (t - t0)) is a
   real-time solution of u' = (t - t0) F(u) on [0, 1], so ode_unique applies. *)
Section Segment.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingS: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {K E : Type} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}.

Variable F : E -> E.
Variable F_lip : forall B : Q, (0 <= B)%Q -> { L : Q | box_lipschitz F B L }.

(* the field along the direction h *)
Definition seg_field (h : K) (x : E) : E := act h (F x).

Lemma seg_field_lip h B : (0 <= B)%Q -> { L : Q | box_lipschitz (seg_field h) B L }.
Proof.
  intros HB. destruct (F_lip B HB) as [L [L0 HL]].
  set (c := qupper (`|h|)). assert (c0 : (0 <= c)%Q) by apply nat_Q_nonneg.
  assert (Hc : `|h| <= inject_Q c) by apply qupper_spec.
  exists (c * L)%Q. split; [nra|]. intros x y e He C. destruct (HL x y e He C) as [Bx Lx].
  rewrite archimedean.Qmult. unfold seg_field. split.
  - apply (le_trans _ _ _ (norm_act _ _)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
  - rewrite <- act_vsub_r. apply (le_trans _ _ _ (norm_act _ _)).
    setoid_replace (inject_Q c * inject_Q L * e) with (inject_Q c * (inject_Q L * e)) by ring.
    apply mul_le_le_compat_pos; auto; apply norm_nonneg.
Qed.

(* y on the segment from t0 in direction h, as a function of s in [0, 1] *)
Lemma seg_solution (D : K -> Prop) y t0 h : ode_solution_on D F y ->
  (forall s, in_interval 0 1 s -> D (vadd t0 (vscale s h))) ->
  ode_solution (seg_field h) 0 1 (fun s => y (vadd t0 (vscale s h))).
Proof.
  intros Dy Seg eps He.
  set (c := (qupper (`|h|) + 1)%Q). assert (c0 : (0 < c)%Q) by (pose proof (nat_Q_nonneg (upper (`|h|))); unfold c, qupper; lra).
  assert (Hc : `|h| <= inject_Q c).
  { apply (le_trans _ _ _ (qupper_spec _)). apply archimedean.Qle. unfold c. lra. }
  destruct (Dy (eps / c)%Q ltac:(apply Qlt_shift_div_l; lra)) as [del [Pd Sd]].
  exists (del / c)%Q. split; [apply Qlt_shift_div_l; lra|].
  intros s1 s2 I1 I2 Hs. cbv beta.
  set (T1 := vadd t0 (vscale s1 h)). set (T2 := vadd t0 (vscale s2 h)).
  assert (DT : vsub T2 T1 == vscale (s2 - s1) h).
  { unfold T1, T2. rewrite vsub_vadd, vsub_diag, vadd0_l, vscale_sub_l. reflexivity. }
  assert (N : `|vsub T2 T1| == abs (s2 - s1) * `|h|) by (rewrite DT; apply norm_scale).
  assert (A0 : 0 <= abs (s2 - s1)) by apply abs_nonneg.
  assert (Hd : `|vsub T2 T1| <= inject_Q del).
  { rewrite N. apply (le_trans _ (inject_Q (del / c) * inject_Q c)).
    - apply mul_le_le_compat_pos; auto; apply norm_nonneg.
    - rewrite <- archimedean.Qmult. apply archimedean.Qle. rewrite Qmult_comm. apply Qle_lteq; right; field; lra. }
  pose proof (Sd T1 T2 (Seg s1 I1) (Seg s2 I2) Hd) as S.
  assert (V : act (vsub T2 T1) (F (y T1)) == vscale (s2 - s1) (seg_field h (y T1))).
  { rewrite DT. unfold seg_field. apply act_vscale_l. }
  rewrite V, N in S. change (`|vsub s2 s1|) with (abs (s2 - s1)).
  apply (le_trans _ _ _ S).
  setoid_replace (inject_Q (eps / c) * (abs (s2 - s1) * `|h|)) with (abs (s2 - s1) * (inject_Q (eps / c) * `|h|)) by ring.
  setoid_replace (inject_Q eps * abs (s2 - s1)) with (abs (s2 - s1) * inject_Q eps) by ring.
  apply mul_le_compat_pos; [exact A0|].
  apply (le_trans _ (inject_Q (eps / c) * inject_Q c)).
  - apply mul_le_compat_pos; [apply inject_Q_nonneg; apply Qle_shift_div_l; lra|exact Hc].
  - rewrite <- archimedean.Qmult. apply archimedean.Qle. apply Qle_lteq; right; field; lra.
Qed.

(* uniqueness along a segment: if the segment from t0 to t lies in D and y, z agree at t0,
   then they agree at t *)
Theorem ode_unique_segment (D : K -> Prop) y z t0 t :
  ode_solution_on D F y -> ode_solution_on D F z ->
  D t0 -> D t -> (forall s, in_interval 0 1 s -> D (vadd t0 (vscale s (vsub t t0)))) ->
  y t0 == z t0 -> y t == z t.
Proof.
  intros Dy Dz D0 Dt Seg E0. set (h := vsub t t0) in *.
  assert (I0 : in_interval 0 1 (0 : R)) by (split; [apply le_refl|apply le_0_1]).
  assert (I1 : in_interval 0 1 (1 : R)) by (split; [apply le_0_1|apply le_refl]).
  assert (P0 : vadd t0 (vscale 0 h) == t0) by (rewrite vscale_zero; apply vadd0).
  assert (P1 : vadd t0 (vscale 1 h) == t).
  { rewrite vscale1. unfold h. rewrite vaddC. symmetry. apply vadd_vsub. }
  pose proof (ode_unique (seg_field h) (seg_field_lip h) 0 1 _ _ (seg_solution D y t0 h Dy Seg) (seg_solution D z t0 h Dz Seg)) as U.
  assert (U0 : y (vadd t0 (vscale 0 h)) == z (vadd t0 (vscale 0 h))).
  { rewrite (deriv_proper_on D y _ Dy _ _ (Seg 0 I0) D0 P0), (deriv_proper_on D z _ Dz _ _ (Seg 0 I0) D0 P0). exact E0. }
  pose proof (U U0 1 I1) as U1. cbv beta in U1.
  rewrite (deriv_proper_on D y _ Dy _ _ (Seg 1 I1) Dt P1), (deriv_proper_on D z _ Dz _ _ (Seg 1 I1) Dt P1) in U1. exact U1.
Qed.
End Segment.

(* polynomial fields on E^(d+1) with the maximum norm, E a normed algebra *)
Section Polynomial.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

(* the maximum of the constants of the components *)
Lemma poly_field_lip (B : Q) : (0 <= B)%Q -> { L : Q | box_lipschitz (poly_field p) B L }.
Proof.
  intros HB. set (Lf := fun i => proj1_sig (poly_lip _ (tuple_nth i p 0) B HB)).
  set (L := fold_right Qmax 0%Q (map Lf (seq 0 (S d)))).
  exists L. split; [apply fold_max_nonneg|]. intros x y e He [Cx [Cy Cxy]].
  assert (C : comp_close B x y e).
  { intros k K. rewrite (tuple_nth_default x k 0 vzero K), (tuple_nth_default y k 0 vzero K).
    pose proof (norm_le_max_norm (CR := CR) (vsub x y) k K) as N. rewrite vsub_nth in N by exact K.
    repeat split.
    - apply (le_trans _ _ _ (norm_le_max_norm (CR := CR) x k K) Cx).
    - apply (le_trans _ _ _ (norm_le_max_norm (CR := CR) y k K) Cy).
    - apply (le_trans _ _ _ N Cxy). }
  assert (G : forall i, (i < S d)%nat -> (Lf i <= L)%Q) by (intros i Hi; exact (fold_max_ge Lf (seq 0 (S d)) i (in_seq0 i (S d) Hi))).
  assert (IL : 0 <= inject_Q L) by (apply iq_nonneg, fold_max_nonneg).
  split.
  - apply max_norm_lub; [exact IL|]. intros i Hi.
    rewrite (tuple_nth_default _ i vzero 0 Hi), poly_field_nth by exact Hi.
    specialize (G i Hi). unfold Lf in G. destruct (poly_lip _ (tuple_nth i p 0) B HB) as [Li [Li0 HLi]]. cbn [proj1_sig] in G.
    apply (le_trans _ _ _ (proj1 (HLi x y e He C))). apply archimedean.Qle, G.
  - apply max_norm_lub; [apply mul_pos_pos; auto|]. intros i Hi.
    rewrite vsub_nth, (tuple_nth_default (poly_field p x) i vzero 0 Hi), (tuple_nth_default (poly_field p y) i vzero 0 Hi),
      !poly_field_nth by exact Hi.
    specialize (G i Hi). unfold Lf in G. destruct (poly_lip _ (tuple_nth i p 0) B HB) as [Li [Li0 HLi]]. cbn [proj1_sig] in G.
    apply (le_trans _ _ _ (proj2 (HLi x y e He C))). rewrite !(mulC _ e). apply mul_le_compat_pos; auto. apply archimedean.Qle, G.
Qed.

(* componentwise statements, as used by the solver *)
Theorem solution_unique a b y z
  (Dy : ode_solution (poly_field p) a b y) (Dz : ode_solution (poly_field p) a b z) :
  (forall k, (k <= d)%nat -> tuple_nth k (y a) 0 == tuple_nth k (z a) 0) ->
  forall t k, in_interval a b t -> (k <= d)%nat -> tuple_nth k (y t) 0 == tuple_nth k (z t) 0.
Proof.
  intros E0 t k It Hk. apply tuple_nth_ext2; [|lia].
  apply (ode_unique (poly_field p) poly_field_lip a b y z Dy Dz); auto.
  apply (tuple_nth_ext' _ _ 0 0). intros i Hi. apply E0. lia.
Qed.

Theorem solution_unique_back a b y z
  (Dy : ode_solution (poly_field p) a b y) (Dz : ode_solution (poly_field p) a b z) :
  (forall k, (k <= d)%nat -> tuple_nth k (y b) 0 == tuple_nth k (z b) 0) ->
  forall t k, in_interval a b t -> (k <= d)%nat -> tuple_nth k (y t) 0 == tuple_nth k (z t) 0.
Proof.
  intros Eb t k It Hk. apply tuple_nth_ext2; [|lia].
  apply (ode_unique_back (poly_field p) poly_field_lip a b y z Dy Dz); auto.
  apply (tuple_nth_ext' _ _ 0 0). intros i Hi. apply Eb. lia.
Qed.

(* time in a normed algebra K acting on E: uniqueness along segments *)
Theorem solution_unique_segment {K : Type} `{NormedAlgebra (CR := CR) K} `{!NormedModule K E} (D : K -> Prop) y z t0 t :
  ode_solution_on D (poly_field p) y -> ode_solution_on D (poly_field p) z ->
  D t0 -> D t -> (forall s, in_interval 0 1 s -> D (vadd t0 (vscale s (vsub t t0)))) ->
  y t0 == z t0 -> y t == z t.
Proof. exact (ode_unique_segment (poly_field p) poly_field_lip D y z t0 t). Qed.
End Polynomial.
