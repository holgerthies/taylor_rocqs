(* One solution for a whole run.  A run is given by points pt k and rational step
   sizes hs k with 0 < h_k <= r(pt k) and pt (k+1) = (step solution from pt k)(h_k).
   The pieces of the steps (trajectory.v) are joined into one function on [t_0, t_n]
   by clamping to [0, h_k]:
     run_comp (step from (s, y)) t = step_solution(clamp t) + (run_comp (rest of the run) t - y'),
   which needs no case distinction on t.  It passes through the points of the run
   and has the derivative p(run_comp t) on all of [t_0, t_n].
   Joining derivatives at a point b uses the derivative's continuity at b, which
   follows from the uniform derivative itself (deriv_cont_end, deriv_cont_start).
   The case distinctions x <= b or b <= x in the proofs use le_cases (archimedean.v). *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial polyivp.
Require Import derivative psderivative seriesproduct odederivative taylorcoefficients trajectory.

Section Glue.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma deriv_ext_on f f' g g' a b : (forall x, in_interval a b x -> f x == g x) ->
  (forall x, in_interval a b x -> f' x == g' x) -> is_derivative_real f f' a b -> is_derivative_real g g' a b.
Proof.
  intros Ef Ef' D eps He. destruct (D eps He) as [d [Pd ms]]. exists d. split; [exact Pd|].
  intros x y Hx Hy Hr. rewrite <- (Ef x Hx), <- (Ef y Hy), <- (Ef' x Hx). apply ms; auto.
Qed.

Lemma abs_le_sub u v : u <= v -> abs (v - u) == v - u.
Proof. intros. apply abs_pos. apply sub_nonneg. auto. Qed.

Lemma abs_sym u v : abs (u - v) == abs (v - u).
Proof. setoid_replace (u - v) with (- (v - u)) by ring. apply abs_opp. Qed.

(* the derivative estimates at (x, y) and (y, x) together *)
Lemma deriv_swap f f' a b e d (D : deriv_bound f f' a b e d) x y :
  in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q d ->
  abs (f' y - f' x) * abs (y - x) <= (inject_Q e + inject_Q e) * abs (y - x).
Proof.
  intros Hx Hy Hr.
  pose proof (D x y Hx Hy Hr) as E1.
  pose proof (D y x Hy Hx ltac:(rewrite abs_sym; auto)) as E2.
  rewrite (abs_sym x y) in E2. rewrite <- abs_mult.
  setoid_replace ((f' y - f' x) * (y - x))
    with ((f y - f x - f' x * (y - x)) + (f x - f y - f' y * (x - y))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)).
  setoid_replace ((inject_Q e + inject_Q e) * abs (y - x))
    with (inject_Q e * abs (y - x) + inject_Q e * abs (y - x)) by ring.
  apply le_le_plus_le; auto.
Qed.

(* D s <= c s with s >= k > 0 gives D <= c *)
Lemma le_div D c s k : Qlt 0 k -> inject_Q k <= s -> D * s <= c * s -> D <= c.
Proof.
  intros K Ks L. apply (le_cases D c); auto. intros C.
  assert (P : 0 <= D - c) by (apply sub_nonneg; auto).
  assert (L1 : (D - c) * inject_Q k <= 0).
  { apply (le_trans _ ((D - c) * s)); [apply mul_le_compat_pos; auto|].
    setoid_replace (0 : R) with (c * s - c * s) by ring.
    setoid_replace ((D - c) * s) with (D * s - c * s) by ring. apply le_plus_compat. auto. }
  assert (I : 0 <= inject_Q (/ k)) by (apply inject_Q_nonneg'; apply Qlt_le_weak, Qinv_lt_0_compat; auto).
  assert (L2 : D - c <= 0).
  { setoid_replace (D - c) with (inject_Q (/ k) * ((D - c) * inject_Q k)).
    - setoid_replace (0 : R) with (inject_Q (/ k) * 0) by ring. apply mul_le_compat_pos; auto.
    - setoid_replace (inject_Q (/ k) * ((D - c) * inject_Q k)) with ((D - c) * (inject_Q k * inject_Q (/ k))) by ring.
      rewrite <- archimedean.Qmult, (iq_eq _ 1) by (apply Qmult_inv_r; intro E; rewrite E in K; discriminate).
      rewrite Q1. ring. }
  apply (le_trans _ (0 + c)); [|setoid_replace (0 + c) with c by ring; apply le_refl].
  setoid_replace D with ((D - c) + c) by ring. apply le_plus_compat. auto.
Qed.

Lemma swap_div f f' a b e d (D : deriv_bound f f' a b e d) k u w : Qlt 0 k ->
  in_interval a b u -> in_interval a b w -> inject_Q k <= abs (u - w) ->
  abs (u - w) <= inject_Q d -> abs (f' u - f' w) <= inject_Q (e + e).
Proof.
  intros K Hu Hw Lk Ld. rewrite archimedean.Qplus.
  apply (le_div _ _ (abs (u - w)) k); auto. apply (deriv_swap f f' a b e d D); auto.
Qed.

Lemma sub_le u v : 0 <= v - u -> u <= v.
Proof. intros L. apply (le_plus_compat _ _ u) in L. setoid_replace (0 + u) with u in L by ring.
  setoid_replace (v - u + u) with v in L by ring. exact L. Qed.

Lemma le_sub u v : u <= v -> 0 <= v - u.
Proof. apply sub_nonneg. Qed.

Lemma le_minus u v w : u <= v -> u - w <= v - w.
Proof. intros. apply le_plus_compat. auto. Qed.

(* the derivative is continuous at the ends of the interval *)
Lemma deriv_cont_end f f' a b (D : is_derivative_real f f' a b) h e : Qlt 0 h -> Qlt 0 e -> inject_Q h <= b - a ->
  exists c, Qlt 0 c /\ forall x, in_interval a b x -> b - x <= inject_Q c -> abs (f' x - f' b) <= inject_Q e.
Proof.
  intros Hh He Lab.
  set (e' := (e * Qmake 1 4)%Q). assert (E' : Qlt 0 e') by (unfold e'; lra).
  destruct (D e' E') as [d [Pd Dd]].
  set (h' := Qmin h d).
  assert (P0 : Qlt 0 h') by (apply Q.min_glb_lt; auto).
  exists (h' * Qmake 1 2)%Q. split; [apply Qmult_lt_0_compat; [auto|reflexivity]|].
  intros x [X0 X1] Xb.
  assert (Hd : inject_Q h' <= inject_Q d) by (apply iq_le, Q.le_min_r).
  assert (Lh : inject_Q h' <= b - a) by (apply (le_trans _ (inject_Q h)); auto; apply iq_le, Q.le_min_l).
  assert (I0 : 0 <= inject_Q h') by (apply inject_Q_nonneg'; lra).
  set (w := b - inject_Q h').
  assert (W : in_interval a b w).
  { split; apply sub_le; unfold w.
    - setoid_replace (b - inject_Q h' - a) with (b - a - inject_Q h') by ring. apply le_sub. auto.
    - setoid_replace (b - (b - inject_Q h')) with (inject_Q h') by ring. auto. }
  assert (B : in_interval a b b) by (split; [apply sub_le, (le_trans _ _ _ I0 Lh)|apply le_refl]).
  assert (Ebw : abs (b - w) == inject_Q h').
  { unfold w. setoid_replace (b - (b - inject_Q h')) with (inject_Q h') by ring. apply abs_pos. auto. }
  assert (Exw : abs (x - w) == inject_Q h' - (b - x)).
  { unfold w. setoid_replace (x - (b - inject_Q h')) with (inject_Q h' - (b - x)) by ring. apply abs_pos.
    apply le_sub. apply (le_trans _ _ _ Xb). apply iq_le. lra. }
  pose proof (swap_div f f' a b e' d Dd h' b w P0 B W ltac:(rewrite Ebw; apply le_refl) ltac:(rewrite Ebw; auto)) as S1.
  pose proof (swap_div f f' a b e' d Dd (h' * Qmake 1 2) x w ltac:(lra) (conj X0 X1) W) as S2.
  assert (Hh2 : inject_Q (h' * Qmake 1 2) <= inject_Q h' - (b - x)).
  { apply sub_le. setoid_replace (inject_Q h' - (b - x) - inject_Q (h' * Qmake 1 2))
      with (inject_Q (h' * Qmake 1 2) - (b - x)) by (rewrite (iq_eq h' (h' * Qmake 1 2 + h' * Qmake 1 2)) at 1 by ring;
                                                    rewrite archimedean.Qplus; ring).
    apply le_sub. auto. }
  rewrite Exw in S2. specialize (S2 Hh2).
  assert (G2 : inject_Q h' - (b - x) <= inject_Q h').
  { apply sub_le. setoid_replace (inject_Q h' - (inject_Q h' - (b - x))) with (b - x) by ring. apply le_sub. auto. }
  specialize (S2 (le_trans _ _ _ G2 Hd)).
  setoid_replace (f' x - f' b) with ((f' x - f' w) + - (f' b - f' w)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp.
  rewrite (iq_eq e ((e' + e') + (e' + e'))) by (unfold e'; ring). rewrite archimedean.Qplus.
  apply le_le_plus_le; auto.
Qed.
Lemma deriv_cont_start f f' a b (D : is_derivative_real f f' a b) h e : Qlt 0 h -> Qlt 0 e -> inject_Q h <= b - a ->
  exists c, Qlt 0 c /\ forall x, in_interval a b x -> x - a <= inject_Q c -> abs (f' x - f' a) <= inject_Q e.
Proof.
  intros Hh He Lab.
  set (e' := (e * Qmake 1 4)%Q). assert (E' : Qlt 0 e') by (unfold e'; lra).
  destruct (D e' E') as [d [Pd Dd]].
  set (h' := Qmin h d).
  assert (P0 : Qlt 0 h') by (apply Q.min_glb_lt; auto).
  exists (h' * Qmake 1 2)%Q. split; [apply Qmult_lt_0_compat; [auto|reflexivity]|].
  intros x [X0 X1] Xa.
  assert (Hd : inject_Q h' <= inject_Q d) by (apply iq_le, Q.le_min_r).
  assert (Lh : inject_Q h' <= b - a) by (apply (le_trans _ (inject_Q h)); auto; apply iq_le, Q.le_min_l).
  assert (I0 : 0 <= inject_Q h') by (apply inject_Q_nonneg'; lra).
  set (w := a + inject_Q h').
  assert (W : in_interval a b w).
  { split; apply sub_le; unfold w.
    - setoid_replace (a + inject_Q h' - a) with (inject_Q h') by ring. auto.
    - setoid_replace (b - (a + inject_Q h')) with (b - a - inject_Q h') by ring. apply le_sub. auto. }
  assert (Aa : in_interval a b a) by (split; [apply le_refl|apply sub_le, (le_trans _ _ _ I0 Lh)]).
  assert (Eaw : abs (a - w) == inject_Q h').
  { rewrite abs_sym. unfold w. setoid_replace (a + inject_Q h' - a) with (inject_Q h') by ring. apply abs_pos. auto. }
  assert (Exw : abs (x - w) == inject_Q h' - (x - a)).
  { rewrite abs_sym. unfold w. setoid_replace (a + inject_Q h' - x) with (inject_Q h' - (x - a)) by ring. apply abs_pos.
    apply le_sub. apply (le_trans _ _ _ Xa). apply iq_le. lra. }
  pose proof (swap_div f f' a b e' d Dd h' a w P0 Aa W ltac:(rewrite Eaw; apply le_refl) ltac:(rewrite Eaw; auto)) as S1.
  pose proof (swap_div f f' a b e' d Dd (h' * Qmake 1 2) x w ltac:(lra) (conj X0 X1) W) as S2.
  assert (Hh2 : inject_Q (h' * Qmake 1 2) <= inject_Q h' - (x - a)).
  { apply sub_le. setoid_replace (inject_Q h' - (x - a) - inject_Q (h' * Qmake 1 2))
      with (inject_Q (h' * Qmake 1 2) - (x - a)) by (rewrite (iq_eq h' (h' * Qmake 1 2 + h' * Qmake 1 2)) at 1 by ring;
                                                    rewrite archimedean.Qplus; ring).
    apply le_sub. auto. }
  rewrite Exw in S2. specialize (S2 Hh2).
  assert (G2 : inject_Q h' - (x - a) <= inject_Q h').
  { apply sub_le. setoid_replace (inject_Q h' - (inject_Q h' - (x - a))) with (x - a) by ring. apply le_sub. auto. }
  specialize (S2 (le_trans _ _ _ G2 Hd)).
  setoid_replace (f' x - f' a) with ((f' x - f' w) + - (f' a - f' w)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp.
  rewrite (iq_eq e ((e' + e') + (e' + e'))) by (unfold e'; ring). rewrite archimedean.Qplus.
  apply le_le_plus_le; auto.
Qed.

(* joining derivatives on [a, b] and [b, c] *)
Lemma glue_identity f f' x y b :
  f y - f x - f' x * (y - x) ==
  (f b - f x - f' x * (b - x)) + (f y - f b - f' b * (y - b)) + (f' b - f' x) * (y - b).
Proof. ring. Qed.

Lemma glue_bound (u v w s t : R) e : abs u <= inject_Q e * s -> abs v <= inject_Q e * s ->
  abs w <= inject_Q e -> abs t <= s -> 0 <= inject_Q e ->
  abs (u + v + w * t) <= inject_Q (e + e + e) * s.
Proof.
  intros U V W T E0. rewrite !archimedean.Qplus.
  apply (le_trans _ _ _ (abs_triangle _ _)).
  setoid_replace ((inject_Q e + inject_Q e + inject_Q e) * s)
    with ((inject_Q e * s + inject_Q e * s) + inject_Q e * s) by ring.
  apply le_le_plus_le; [apply (le_trans _ _ _ (abs_triangle _ _)); apply le_le_plus_le; auto|].
  rewrite abs_mult. apply mul_le_le_compat_pos; auto; apply abs_nonneg.
Qed.

Lemma deriv_glue f f' a b c (Dl : is_derivative_real f f' a b) (Dr : is_derivative_real f f' b c) :
  (forall e, Qlt 0 e -> exists cl, Qlt 0 cl /\
     forall x, in_interval a b x -> b - x <= inject_Q cl -> abs (f' x - f' b) <= inject_Q e) ->
  (forall e, Qlt 0 e -> exists cr, Qlt 0 cr /\
     forall x, in_interval b c x -> x - b <= inject_Q cr -> abs (f' x - f' b) <= inject_Q e) ->
  is_derivative_real f f' a c.
Proof.
  intros Cl' Cr' e He. set (e3 := (e * Qmake 1 3)%Q).
  assert (E3 : Qlt 0 e3) by (unfold e3; lra).
  destruct (Dl e3 E3) as [dl [Pl Sl]]. destruct (Dr e3 E3) as [dr [Pr Sr]].
  destruct (Cl' e3 E3) as [cl [Pcl Cl]]. destruct (Cr' e3 E3) as [cr [Pcr Cr]].
  exists (Qmin (Qmin dl dr) (Qmin cl cr)). split; [repeat apply Q.min_glb_lt; auto|].
  - intros x y [X0 X1] [Y0 Y1] Hr.
    assert (I3 : 0 <= inject_Q e3) by (apply inject_Q_nonneg'; lra).
    assert (R1 : abs (y - x) <= inject_Q dl)
      by (apply (le_trans _ _ _ Hr), iq_le; apply (Qle_trans _ _ _ (Q.le_min_l _ _)), Q.le_min_l).
    assert (R2 : abs (y - x) <= inject_Q dr)
      by (apply (le_trans _ _ _ Hr), iq_le; apply (Qle_trans _ _ _ (Q.le_min_l _ _)), Q.le_min_r).
    assert (R3 : abs (y - x) <= inject_Q cl)
      by (apply (le_trans _ _ _ Hr), iq_le; apply (Qle_trans _ _ _ (Q.le_min_r _ _)), Q.le_min_l).
    assert (R4 : abs (y - x) <= inject_Q cr)
      by (apply (le_trans _ _ _ Hr), iq_le; apply (Qle_trans _ _ _ (Q.le_min_r _ _)), Q.le_min_r).
    assert (Ee : inject_Q e == inject_Q (e3 + e3 + e3)) by (apply iq_eq; unfold e3; ring).
    assert (Sc : inject_Q e3 * abs (y - x) <= inject_Q e * abs (y - x)).
    { rewrite (mulC (inject_Q e3)), (mulC (inject_Q e)). apply mul_le_compat_pos; [apply abs_nonneg|].
      apply iq_le. unfold e3. lra. }
    apply (le_cases x b); intros Xb; apply (le_cases y b); intros Yb.
    + apply (le_trans _ _ _ (Sl x y (conj X0 Xb) (conj Y0 Yb) R1)). exact Sc.
    + (* x <= b <= y *)
      rewrite (glue_identity f f' x y b), Ee.
      assert (Bx : abs (b - x) <= abs (y - x)).
      { rewrite !abs_le_sub; auto; [|apply (le_trans _ _ _ Xb Yb)]. apply le_minus. auto. }
      assert (By : abs (y - b) <= abs (y - x)).
      { rewrite (abs_le_sub b y), (abs_le_sub x y) by (auto; apply (le_trans _ _ _ Xb Yb)).
        apply sub_le. setoid_replace (y - x - (y - b)) with (b - x) by ring. apply le_sub. auto. }
      apply glue_bound; auto.
      * apply (le_trans _ _ _ (Sl x b (conj X0 Xb) (conj (le_trans _ _ _ X0 Xb) (le_refl _))
                                  (le_trans _ _ _ Bx R1))).
        apply mul_le_compat_pos; auto.
      * apply (le_trans _ _ _ (Sr b y (conj (le_refl _) (le_trans _ _ _ Yb Y1)) (conj Yb Y1)
                                  (le_trans _ _ _ By R2))).
        apply mul_le_compat_pos; auto.
      * rewrite abs_sym. apply Cl; auto; [split; auto|]. rewrite <- (abs_le_sub x b Xb). apply (le_trans _ _ _ Bx R3).
    + (* y <= b <= x *)
      rewrite (glue_identity f f' x y b), Ee.
      assert (Bx : abs (b - x) <= abs (y - x)).
      { rewrite (abs_sym b x), (abs_sym y x), !abs_le_sub; auto; [|apply (le_trans _ _ _ Yb Xb)].
        apply sub_le. setoid_replace (x - y - (x - b)) with (b - y) by ring. apply le_sub. auto. }
      assert (By : abs (y - b) <= abs (y - x)).
      { rewrite (abs_sym y b), (abs_sym y x), !abs_le_sub; auto; [|apply (le_trans _ _ _ Yb Xb)].
        apply le_minus. auto. }
      apply glue_bound; auto.
      * apply (le_trans _ _ _ (Sr x b (conj Xb X1) (conj (le_refl _) (le_trans _ _ _ Xb X1))
                                  (le_trans _ _ _ Bx R2))).
        apply mul_le_compat_pos; auto.
      * apply (le_trans _ _ _ (Sl b y (conj (le_trans _ _ _ Y0 Yb) (le_refl _)) (conj Y0 Yb)
                                  (le_trans _ _ _ By R1))).
        apply mul_le_compat_pos; auto.
      * rewrite abs_sym. apply Cr; auto; [split; auto|]. rewrite <- (abs_le_sub b x Xb).
        rewrite <- abs_sym. apply (le_trans _ _ _ Bx R4).
    + apply (le_trans _ _ _ (Sr x y (conj Xb X1) (conj Yb Y1) R2)). exact Sc.
Qed.
End Glue.

Section Run.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing2: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Variables (d : nat) (p : (@mpoly R (S d))^(S d)).

(* a rational lower bound of the step size: r = 1 / (4 R) >= 1 / (4 (upper R + 1)),
   for the weight exponent kw *)
Definition rad_lower kw y : Q := Qinv (4 * qnat (S (upper (Rb d p y kw)))).

Lemma rad_lower_pos kw y : Qlt 0 (rad_lower kw y).
Proof. apply Qinv_lt_0_compat. rewrite qnat_S. pose proof (qnat_nonneg (upper (Rb d p y kw))). lra. Qed.

Lemma rad_lower_le kw y : inject_Q (rad_lower kw y) <= rad d p y kw.
Proof.
  set (u := upper (Rb d p y kw)). set (N := inject_Q (qnat (S u))).
  assert (RN : Rb d p y kw <= N).
  { apply (le_trans _ _ _ (upper_spec _)). fold u. rewrite ntimes_spec, mul1, embNatQ.
    apply iq_le. change (qnat u <= qnat (S u))%Q. rewrite qnat_S. lra. }
  assert (F0 : (0 : R) <= inject_Q 4) by (apply inject_Q_nonneg'; discriminate).
  assert (R0 : 0 <= inject_Q 4 * rad d p y kw) by (apply mul_pos_pos; [exact F0|apply rad_nonneg]).
  assert (One : 1 <= inject_Q 4 * rad d p y kw * N).
  { pose proof (rad_spec d p y kw) as E0.
    apply (le_trans _ (inject_Q 4 * rad d p y kw * Rb d p y kw)).
    - setoid_replace (inject_Q 4 * rad d p y kw * Rb d p y kw) with (inject_Q 4 * Rb d p y kw * rad d p y kw) by ring.
      rewrite E0. apply le_refl.
    - apply mul_le_compat_pos; auto. }
  assert (I0 : 0 <= inject_Q (rad_lower kw y)) by (apply inject_Q_nonneg', Qlt_le_weak, rad_lower_pos).
  assert (E : inject_Q (rad_lower kw y) * (inject_Q 4 * N) == 1).
  { unfold N. rewrite <- Q1, <- !archimedean.Qmult. apply iq_eq. unfold rad_lower.
    rewrite Qmult_comm. apply Qmult_inv_r. intro Z. rewrite qnat_S in Z. fold u in Z. pose proof (qnat_nonneg u). lra. }
  apply (le_trans _ (inject_Q (rad_lower kw y) * (inject_Q 4 * rad d p y kw * N))).
  - setoid_replace (inject_Q (rad_lower kw y)) with (inject_Q (rad_lower kw y) * 1) at 1 by ring. apply mul_le_compat_pos; auto.
  - setoid_replace (inject_Q (rad_lower kw y) * (inject_Q 4 * rad d p y kw * N)) with (rad d p y kw * (inject_Q (rad_lower kw y) * (inject_Q 4 * N))) by ring.
    rewrite E, mul1. apply le_refl.
Qed.

(* values of the step solution at 0 and at r *)
Lemma Ysol_proper y kw k t1 t2 : (k <= d)%nat -> t1 == t2 ->
  tuple_nth k (Ysol d p y kw t1) 0 == tuple_nth k (Ysol d p y kw t2) 0.
Proof. intros K E. unfold Ysol. rewrite (sol_proper d p y kw t1 t2 E). reflexivity. Qed.

Lemma Ysol_zero y kw k : (k <= d)%nat -> tuple_nth k (Ysol d p y kw 0) 0 == tuple_nth k y 0.
Proof.
  intros K. rewrite Ysol_nth by lia. rewrite (tuple_nth_proper k _ _ (sol_zero d p y kw) 0 0 (reflexivity _)), vec0_nth. ring.
Qed.

(* the run: points pt k, step sizes h k, weight exponents ks k; valid for the steps k < n *)
Variables (pt : nat -> R^(S d)) (hs : nat -> Q) (ks : nat -> nat) (n : nat).
Definition h k := inject_Q (hs k).
Hypothesis hs_pos : forall k, (k < n)%nat -> Qlt 0 (hs k).
Hypothesis h_rad : forall k, (k < n)%nat -> h k <= rad d p (pt k) (ks k).
Hypothesis pt_next : forall k i, (k < n)%nat -> (i <= d)%nat ->
  tuple_nth i (Ysol d p (pt k) (ks k) (h k)) 0 == tuple_nth i (pt (S k)) 0.

Lemma h_nonneg k : (k < n)%nat -> 0 <= h k.
Proof. intros K. apply inject_Q_nonneg', Qlt_le_weak, hs_pos, K. Qed.

(* component i of the run of m steps from step k at time s *)
Fixpoint run_comp m k s i t : R :=
  match m with
  | O => tuple_nth i (pt k) 0
  | S m => tuple_nth i (Ysol d p (pt k) (ks k) (clamp (h k) (t - s))) 0
          + (run_comp m (S k) (s + h k) i t - tuple_nth i (pt (S k)) 0)
  end.

Definition run_curve m k s t : R^(S d) := proj1_sig (seq_to_tuple (def := 0) (fun i => run_comp m k s i t) (S d)).

Lemma run_curve_nth m k s t i : (i < S d)%nat -> tuple_nth i (run_curve m k s t) 0 = run_comp m k s i t.
Proof. intros. unfold run_curve. destruct seq_to_tuple; simpl; auto. Qed.

(* the times of the run *)
Fixpoint run_end m k s := match m with O => s | S m => run_end m (S k) (s + h k) end.

Lemma le_add_h s k : (k < n)%nat -> s <= s + h k.
Proof. intros K. apply sub_le. setoid_replace (s + h k - s) with (h k) by ring. apply h_nonneg, K. Qed.

Lemma run_end_ge m : forall k s, (k + m <= n)%nat -> s <= run_end m k s.
Proof. induction m; intros k s K; simpl; [apply le_refl|]. apply (le_trans _ _ _ (le_add_h s k ltac:(lia))). apply IHm. lia. Qed.

Lemma run_end_app a b : forall k s, run_end (a + b) k s = run_end b (k + a) (run_end a k s).
Proof.
  induction a; intros k s; simpl; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IHa. replace (S k + a)%nat with (k + S a)%nat by lia. reflexivity.
Qed.

(* before s the run is still at pt k *)
Lemma run_comp_before m : forall k s i t, (k + m <= n)%nat -> (i <= d)%nat -> t <= s -> run_comp m k s i t == tuple_nth i (pt k) 0.
Proof.
  induction m; intros k s i t K Hi T; [reflexivity|]. cbn [run_comp].
  rewrite (Ysol_proper (pt k) (ks k) i _ 0 Hi (clamp_low (h k) (h_nonneg k ltac:(lia)) _
             ltac:(apply sub_le; setoid_replace (0 - (t - s)) with (s - t) by ring; apply le_sub; auto))).
  rewrite Ysol_zero, IHm; auto; [ring|lia|]. apply (le_trans _ _ _ T (le_add_h s k ltac:(lia))).
Qed.

(* on [s, s + h] it is the first step *)
Lemma run_comp_first_step m k s i t : (k + S m <= n)%nat -> (i <= d)%nat -> in_interval s (s + h k) t ->
  run_comp (S m) k s i t == tuple_nth i (step_solution d p (ks k) s (pt k) t) 0.
Proof.
  intros K Hi [T0 T1]. cbn [run_comp]. unfold step_solution.
  rewrite (Ysol_proper (pt k) (ks k) i _ (t - s) Hi).
  - rewrite run_comp_before; auto; [ring|lia].
  - apply clamp_id. split; [apply le_sub; auto|]. apply sub_le.
    setoid_replace (h k - (t - s)) with (s + h k - t) by ring. apply le_sub. auto.
Qed.

(* after s + h it is the rest of the run *)
Lemma run_comp_after m k s i t : (k + S m <= n)%nat -> (i <= d)%nat -> s + h k <= t ->
  run_comp (S m) k s i t == run_comp m (S k) (s + h k) i t.
Proof.
  intros K Hi T. cbn [run_comp].
  rewrite (Ysol_proper (pt k) (ks k) i _ (h k) Hi).
  - rewrite pt_next; auto; [ring|lia].
  - apply clamp_high; [apply h_nonneg; lia|]. apply sub_le. setoid_replace (t - s - h k) with (t - (s + h k)) by ring. apply le_sub. auto.
Qed.

(* the glued function passes through the points of the run *)
Theorem run_comp_points m : forall k s j i, (j <= m)%nat -> (k + m <= n)%nat -> (i <= d)%nat ->
  run_comp m k s i (run_end j k s) == tuple_nth i (pt (k + j)) 0.
Proof.
  induction m; intros k s j i J K Hi.
  - destruct j; [rewrite Nat.add_0_r; reflexivity|lia].
  - destruct j.
    + rewrite Nat.add_0_r. apply run_comp_before; auto. apply le_refl.
    + cbn [run_end]. rewrite run_comp_after; auto; [|apply run_end_ge; lia].
      replace (k + S j)%nat with (S k + j)%nat by lia. apply IHm; auto; lia.
Qed.

(* the glued function has the derivative p(run_comp t) on [s, end of the run] *)
Lemma run_curve_eval_eq m k s t i : (i <= d)%nat -> (forall j, (j <= d)%nat -> run_comp m k s j t == tuple_nth j (step_solution d p (ks k) s (pt k) t) 0) ->
  (tuple_nth i p 0).[run_curve m k s t] == (tuple_nth i p 0).[step_solution d p (ks k) s (pt k) t].
Proof.
  intros Hi E. apply (pmeval_proper2 _ _ _ (reflexivity _)). apply (tuple_nth_ext' _ _ 0 0). intros j J.
  rewrite run_curve_nth by auto. apply E. lia.
Qed.

Lemma run_curve_eval_eq2 m m' k k' s s' t i : (i <= d)%nat -> (forall j, (j <= d)%nat -> run_comp m k s j t == run_comp m' k' s' j t) ->
  (tuple_nth i p 0).[run_curve m k s t] == (tuple_nth i p 0).[run_curve m' k' s' t].
Proof.
  intros Hi E. apply (pmeval_proper2 _ _ _ (reflexivity _)). apply (tuple_nth_ext' _ _ 0 0). intros j J.
  rewrite !run_curve_nth by auto. apply E. lia.
Qed.

Theorem run_comp_deriv m : forall k s i, (k + S m <= n)%nat -> (i <= d)%nat ->
  is_derivative_real (fun t => run_comp (S m) k s i t) (fun t => (tuple_nth i p 0).[run_curve (S m) k s t]) s (run_end (S m) k s).
Proof.
  (* on the first step the glued function is the step solution *)
  assert (DL : forall m k s i, (k + S m <= n)%nat -> (i <= d)%nat ->
            is_derivative_real (fun t => run_comp (S m) k s i t) (fun t => (tuple_nth i p 0).[run_curve (S m) k s t]) s (s + h k)).
  { intros m0 k s i K Hi.
    refine (deriv_ext_on _ _ _ _ _ _ _ _ (deriv_restrict _ _ _ _ _ _ (le_refl _) _ (step_solution_deriv_step d p (ks k) s (pt k) i Hi))).
    - intros t T. symmetry. apply run_comp_first_step; auto.
    - intros t T. symmetry. apply run_curve_eval_eq; auto. intros j J. apply run_comp_first_step; auto.
    - apply le_le_plus_le; [apply le_refl|apply h_rad; lia]. }
  induction m; intros k s i K Hi; [apply DL; auto|].
  set (b := s + h k).
  assert (DR : is_derivative_real (fun t => run_comp (S (S m)) k s i t) (fun t => (tuple_nth i p 0).[run_curve (S (S m)) k s t]) b (run_end (S (S m)) k s)).
  { refine (deriv_ext_on _ _ _ _ _ _ _ _ (IHm (S k) b i ltac:(lia) Hi)).
    - intros t [T _]. symmetry. apply run_comp_after; auto.
    - intros t [T _]. symmetry. apply run_curve_eval_eq2; auto. intros j J. apply run_comp_after; auto. }
  pose proof (DL (S m) k s i K Hi) as Dl. fold b in Dl.
  assert (Lb : inject_Q (hs k) <= b - s) by (unfold b; setoid_replace (s + h k - s) with (h k) by ring; apply le_refl).
  assert (Lc : inject_Q (hs (S k)) <= run_end (S (S m)) k s - b).
  { change (run_end (S (S m)) k s) with (run_end m (S (S k)) (b + h (S k))).
    apply (le_trans _ (h (S k))); [apply le_refl|]. apply sub_le.
    setoid_replace (run_end m (S (S k)) (b + h (S k)) - b - h (S k)) with (run_end m (S (S k)) (b + h (S k)) - (b + h (S k))) by ring.
    apply le_sub, run_end_ge. lia. }
  apply (deriv_glue _ _ s b _ Dl DR).
  - intros e He. apply (deriv_cont_end _ _ _ _ Dl (hs k)); auto. apply hs_pos. lia.
  - intros e He. apply (deriv_cont_start _ _ _ _ DR (hs (S k))); auto. apply hs_pos. lia.
Qed.

(* the run of n steps from (t0, pt 0): the glued function run_curve n 0 t0 passes
   through all points (run_end k 0 t0, pt k) and solves y' = p(y) on [t0, run_end n 0 t0] *)
Theorem run_curve_points t0 k : (k <= n)%nat -> run_curve n 0 t0 (run_end k 0 t0) == pt k.
Proof.
  intros K. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite run_curve_nth by auto.
  apply (run_comp_points n 0 t0 k i); auto; lia.
Qed.

Theorem run_curve_deriv t0 i : (0 < n)%nat -> (i <= d)%nat ->
  is_derivative_real (fun t => tuple_nth i (run_curve n 0 t0 t) 0) (fun t => (tuple_nth i p 0).[run_curve n 0 t0 t]) t0 (run_end n 0 t0).
Proof.
  intros N Hi. assert (E : n = S (n - 1)) by lia. rewrite E.
  refine (deriv_ext_on _ _ _ _ _ _ _ _ (run_comp_deriv (n - 1) 0 t0 i ltac:(lia) Hi)).
  - intros. rewrite run_curve_nth by lia. reflexivity.
  - intros. reflexivity.
Qed.
End Run.
