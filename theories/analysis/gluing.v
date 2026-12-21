(* Gluing solutions.
   - deriv_glue: derivatives on [a, b] and [b, c] whose derivatives are continuous at b
     give a derivative on [a, c]; the continuity follows from the uniform derivative
     itself (deriv_cont_end, deriv_cont_start).
   - ode_glue: for a < b < c, two solutions of y' = F(y) on [a, b] and [b, c], E a normed space, that
     agree at b glue to one solution on [a, c]; the time is projected onto [a, b] and onto
     [b, c], so no case distinction on t is needed.
   - run_curve: one solution for a whole run, given by points pt k and rational step
     sizes hs k with 0 < h_k <= r(pt k) and pt (k+1) = (step solution from pt k)(h_k);
     the steps (trajectory.v) are glued one after the other with ode_glue.
   The case distinctions x <= b or b <= x in the proofs use le_cases (archimedean.v). *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial polyivp.
Require Import normedspace normedalgebra derivative odesolution psderivative seriesproduct qpower realpowers intervalproj polystep trajectory.

Section Glue.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma abs_le_sub u v : u <= v -> abs (v - u) == v - u.
Proof. intros. apply abs_pos. apply sub_nonneg. auto. Qed.

Lemma abs_sym u v : abs (u - v) == abs (v - u).
Proof. setoid_replace (u - v) with (- (v - u)) by ring. apply abs_opp. Qed.

(* D s <= c s with s >= k > 0 gives D <= c *)
Lemma le_div D c s k : Qlt 0 k -> inject_Q k <= s -> D * s <= c * s -> D <= c.
Proof.
  intros K Ks L. apply (le_cases D c); auto. intros C.
  assert (P : 0 <= D - c) by (apply sub_nonneg; auto).
  assert (L1 : (D - c) * inject_Q k <= 0).
  { apply (le_trans _ ((D - c) * s)); [apply mul_le_compat_pos; auto|].
    setoid_replace (0 : R) with (c * s - c * s) by ring.
    setoid_replace ((D - c) * s) with (D * s - c * s) by ring. apply le_plus_compat. auto. }
  assert (I : 0 <= inject_Q (/ k)) by (apply inject_Q_nonneg; apply Qlt_le_weak, Qinv_lt_0_compat; auto).
  assert (L2 : D - c <= 0).
  { setoid_replace (D - c) with (inject_Q (/ k) * ((D - c) * inject_Q k)).
    - setoid_replace (0 : R) with (inject_Q (/ k) * 0) by ring. apply mul_le_compat_pos; auto.
    - setoid_replace (inject_Q (/ k) * ((D - c) * inject_Q k)) with ((D - c) * (inject_Q k * inject_Q (/ k))) by ring.
      rewrite <- archimedean.Qmult, (iq_eq _ 1) by (apply Qmult_inv_r; intro E; rewrite E in K; discriminate).
      rewrite Q1. ring. }
  apply (le_trans _ (0 + c)); [|setoid_replace (0 + c) with c by ring; apply le_refl].
  setoid_replace D with ((D - c) + c) by ring. apply le_plus_compat. auto.
Qed.

Lemma sub_le u v : 0 <= v - u -> u <= v.
Proof. intros L. apply (le_plus_compat _ _ u) in L. setoid_replace (0 + u) with u in L by ring.
  setoid_replace (v - u + u) with v in L by ring. exact L. Qed.

Section General.
Context {E} `{NormedSpace (CR := CR) E}.

(* the derivative estimates at (x, y) and (y, x) together *)
Lemma deriv_swap f f' a b e d (D : deriv_bound f f' a b e d) x y :
  in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q d ->
  `|vsub (f' y) (f' x)| * abs (y - x) <= (inject_Q e + inject_Q e) * abs (y - x).
Proof.
  intros Hx Hy Hr. pose proof (deriv_bound_elim _ _ _ _ _ _ D) as D'.
  rewrite (mulC (`|vsub (f' y) (f' x)|)), <- norm_scale, vscale_vsub, (vsub_split _ (vsub (f y) (f x))).
  apply (le_trans _ _ _ (norm_triangle _ _)).
  setoid_replace ((inject_Q e + inject_Q e) * abs (y - x)) with (inject_Q e * abs (y - x) + inject_Q e * abs (y - x)) by ring.
  apply le_le_plus_le; [rewrite norm_vsub_sym; apply (deriv_bound_swap f f' a b e d); auto|apply D'; auto].
Qed.

Lemma swap_div f f' a b e d (D : deriv_bound f f' a b e d) k u w : Qlt 0 k ->
  in_interval a b u -> in_interval a b w -> inject_Q k <= abs (u - w) ->
  abs (u - w) <= inject_Q d -> `|vsub (f' u) (f' w)| <= inject_Q (e + e).
Proof.
  intros K Hu Hw Lk Ld. rewrite archimedean.Qplus.
  apply (le_div _ _ (abs (u - w)) k); auto. apply (deriv_swap f f' a b e d D); auto.
Qed.

(* the derivative is continuous at the ends of the interval *)
Lemma deriv_cont_end f f' a b (D : is_derivative f f' a b) h e : Qlt 0 h -> Qlt 0 e -> inject_Q h <= b - a ->
  {c : Q | Qlt 0 c /\ forall x, in_interval a b x -> b - x <= inject_Q c -> `|vsub (f' x) (f' b)| <= inject_Q e}.
Proof.
  intros Hh He Lab.
  set (e' := (e * Qmake 1 4)%Q). assert (E' : Qlt 0 e') by (unfold e'; lra).
  destruct (D e' E') as [d [Pd Dd]].
  set (h' := Qmin h d).
  assert (P0 : Qlt 0 h') by (apply Q.min_glb_lt; auto).
  exists (h' * Qmake 1 2)%Q. split; [apply Qmult_lt_0_compat; [auto|reflexivity]|].
  intros x [X0 X1] Xb.
  assert (Hd : inject_Q h' <= inject_Q d) by (apply archimedean.Qle, Q.le_min_r).
  assert (Lh : inject_Q h' <= b - a) by (apply (le_trans _ (inject_Q h)); auto; apply archimedean.Qle, Q.le_min_l).
  assert (I0 : 0 <= inject_Q h') by (apply inject_Q_nonneg; lra).
  set (w := b - inject_Q h').
  assert (W : in_interval a b w).
  { split; apply sub_le; unfold w.
    - setoid_replace (b - inject_Q h' - a) with (b - a - inject_Q h') by ring. apply sub_nonneg. auto.
    - setoid_replace (b - (b - inject_Q h')) with (inject_Q h') by ring. auto. }
  assert (B : in_interval a b b) by (split; [apply sub_le, (le_trans _ _ _ I0 Lh)|apply le_refl]).
  assert (Ebw : abs (b - w) == inject_Q h').
  { unfold w. setoid_replace (b - (b - inject_Q h')) with (inject_Q h') by ring. apply abs_pos. auto. }
  assert (Exw : abs (x - w) == inject_Q h' - (b - x)).
  { unfold w. setoid_replace (x - (b - inject_Q h')) with (inject_Q h' - (b - x)) by ring. apply abs_pos.
    apply sub_nonneg. apply (le_trans _ _ _ Xb). apply archimedean.Qle. lra. }
  pose proof (swap_div f f' a b e' d Dd h' b w P0 B W ltac:(rewrite Ebw; apply le_refl) ltac:(rewrite Ebw; auto)) as S1.
  pose proof (swap_div f f' a b e' d Dd (h' * Qmake 1 2) x w ltac:(lra) (conj X0 X1) W) as S2.
  assert (Hh2 : inject_Q (h' * Qmake 1 2) <= inject_Q h' - (b - x)).
  { apply sub_le. setoid_replace (inject_Q h' - (b - x) - inject_Q (h' * Qmake 1 2))
      with (inject_Q (h' * Qmake 1 2) - (b - x)) by (rewrite (iq_eq h' (h' * Qmake 1 2 + h' * Qmake 1 2)) at 1 by ring;
                                                    rewrite archimedean.Qplus; ring).
    apply sub_nonneg. auto. }
  rewrite Exw in S2. specialize (S2 Hh2).
  assert (G2 : inject_Q h' - (b - x) <= inject_Q h').
  { apply sub_le. setoid_replace (inject_Q h' - (inject_Q h' - (b - x))) with (b - x) by ring. apply sub_nonneg. auto. }
  specialize (S2 (le_trans _ _ _ G2 Hd)).
  apply (le_trans _ _ _ (norm_vsub_triangle _ (f' w) _)). rewrite (norm_vsub_sym (f' w)).
  rewrite (iq_eq e ((e' + e') + (e' + e'))) by (unfold e'; ring). rewrite archimedean.Qplus.
  apply le_le_plus_le; auto.
Qed.
Lemma deriv_cont_start f f' a b (D : is_derivative f f' a b) h e : Qlt 0 h -> Qlt 0 e -> inject_Q h <= b - a ->
  {c : Q | Qlt 0 c /\ forall x, in_interval a b x -> x - a <= inject_Q c -> `|vsub (f' x) (f' a)| <= inject_Q e}.
Proof.
  intros Hh He Lab.
  set (e' := (e * Qmake 1 4)%Q). assert (E' : Qlt 0 e') by (unfold e'; lra).
  destruct (D e' E') as [d [Pd Dd]].
  set (h' := Qmin h d).
  assert (P0 : Qlt 0 h') by (apply Q.min_glb_lt; auto).
  exists (h' * Qmake 1 2)%Q. split; [apply Qmult_lt_0_compat; [auto|reflexivity]|].
  intros x [X0 X1] Xa.
  assert (Hd : inject_Q h' <= inject_Q d) by (apply archimedean.Qle, Q.le_min_r).
  assert (Lh : inject_Q h' <= b - a) by (apply (le_trans _ (inject_Q h)); auto; apply archimedean.Qle, Q.le_min_l).
  assert (I0 : 0 <= inject_Q h') by (apply inject_Q_nonneg; lra).
  set (w := a + inject_Q h').
  assert (W : in_interval a b w).
  { split; apply sub_le; unfold w.
    - setoid_replace (a + inject_Q h' - a) with (inject_Q h') by ring. auto.
    - setoid_replace (b - (a + inject_Q h')) with (b - a - inject_Q h') by ring. apply sub_nonneg. auto. }
  assert (Aa : in_interval a b a) by (split; [apply le_refl|apply sub_le, (le_trans _ _ _ I0 Lh)]).
  assert (Eaw : abs (a - w) == inject_Q h').
  { rewrite abs_sym. unfold w. setoid_replace (a + inject_Q h' - a) with (inject_Q h') by ring. apply abs_pos. auto. }
  assert (Exw : abs (x - w) == inject_Q h' - (x - a)).
  { rewrite abs_sym. unfold w. setoid_replace (a + inject_Q h' - x) with (inject_Q h' - (x - a)) by ring. apply abs_pos.
    apply sub_nonneg. apply (le_trans _ _ _ Xa). apply archimedean.Qle. lra. }
  pose proof (swap_div f f' a b e' d Dd h' a w P0 Aa W ltac:(rewrite Eaw; apply le_refl) ltac:(rewrite Eaw; auto)) as S1.
  pose proof (swap_div f f' a b e' d Dd (h' * Qmake 1 2) x w ltac:(lra) (conj X0 X1) W) as S2.
  assert (Hh2 : inject_Q (h' * Qmake 1 2) <= inject_Q h' - (x - a)).
  { apply sub_le. setoid_replace (inject_Q h' - (x - a) - inject_Q (h' * Qmake 1 2))
      with (inject_Q (h' * Qmake 1 2) - (x - a)) by (rewrite (iq_eq h' (h' * Qmake 1 2 + h' * Qmake 1 2)) at 1 by ring;
                                                    rewrite archimedean.Qplus; ring).
    apply sub_nonneg. auto. }
  rewrite Exw in S2. specialize (S2 Hh2).
  assert (G2 : inject_Q h' - (x - a) <= inject_Q h').
  { apply sub_le. setoid_replace (inject_Q h' - (inject_Q h' - (x - a))) with (x - a) by ring. apply sub_nonneg. auto. }
  specialize (S2 (le_trans _ _ _ G2 Hd)).
  apply (le_trans _ _ _ (norm_vsub_triangle _ (f' w) _)). rewrite (norm_vsub_sym (f' w)).
  rewrite (iq_eq e ((e' + e') + (e' + e'))) by (unfold e'; ring). rewrite archimedean.Qplus.
  apply le_le_plus_le; auto.
Qed.

(* joining derivatives on [a, b] and [b, c] *)
Lemma glue_split (fx fy fb gx gb : E) (s1 s2 : R) :
  vsub (vsub fy fx) (vscale (s1 + s2) gx) ==
  vadd (vsub (vsub fb fx) (vscale s1 gx)) (vadd (vsub (vsub fy fb) (vscale s2 gb)) (vscale s2 (vsub gb gx))).
Proof.
  rewrite vscale_addl, (vsub_split fy fb fx), (vaddC (vsub fy fb)), vsub_vadd. apply vadd_proper; [reflexivity|].
  rewrite vscale_vsub. apply vsub_split.
Qed.

Lemma glue_bound (u v w : E) (t s : R) e : `|u| <= inject_Q e * s -> `|v| <= inject_Q e * s ->
  `|w| <= inject_Q e -> abs t <= s -> 0 <= inject_Q e ->
  `|vadd u (vadd v (vscale t w))| <= inject_Q (e + e + e) * s.
Proof.
  intros U V W T E0. rewrite !archimedean.Qplus.
  apply (le_trans _ _ _ (norm_triangle _ _)).
  setoid_replace ((inject_Q e + inject_Q e + inject_Q e) * s)
    with (inject_Q e * s + (inject_Q e * s + s * inject_Q e)) by ring.
  apply le_le_plus_le; auto. apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le; auto.
  rewrite norm_scale. apply mul_le_le_compat_pos; auto; [apply abs_nonneg|apply norm_nonneg].
Qed.

Lemma deriv_glue f f' a b c (Dl : is_derivative f f' a b) (Dr : is_derivative f f' b c) :
  (forall e, Qlt 0 e -> {cl : Q | Qlt 0 cl /\
     forall x, in_interval a b x -> b - x <= inject_Q cl -> `|vsub (f' x) (f' b)| <= inject_Q e}) ->
  (forall e, Qlt 0 e -> {cr : Q | Qlt 0 cr /\
     forall x, in_interval b c x -> x - b <= inject_Q cr -> `|vsub (f' x) (f' b)| <= inject_Q e}) ->
  is_derivative f f' a c.
Proof.
  intros Cl' Cr' e He. set (e3 := (e * Qmake 1 3)%Q).
  assert (E3 : Qlt 0 e3) by (unfold e3; lra).
  destruct (Dl e3 E3) as [dl [Pl Sl]]. destruct (Dr e3 E3) as [dr [Pr Sr]].
  destruct (Cl' e3 E3) as [cl [Pcl Cl]]. destruct (Cr' e3 E3) as [cr [Pcr Cr]].
  real_bound Sl. real_bound Sr.
  exists (Qmin (Qmin dl dr) (Qmin cl cr)). split; [repeat apply Q.min_glb_lt; auto|]. apply deriv_bound_intro.
  intros x y [X0 X1] [Y0 Y1] Hr.
  assert (I3 : 0 <= inject_Q e3) by (apply inject_Q_nonneg; lra).
  assert (R1 : abs (y - x) <= inject_Q dl)
    by (apply (le_trans _ _ _ Hr), archimedean.Qle; apply (Qle_trans _ _ _ (Q.le_min_l _ _)), Q.le_min_l).
  assert (R2 : abs (y - x) <= inject_Q dr)
    by (apply (le_trans _ _ _ Hr), archimedean.Qle; apply (Qle_trans _ _ _ (Q.le_min_l _ _)), Q.le_min_r).
  assert (R3 : abs (y - x) <= inject_Q cl)
    by (apply (le_trans _ _ _ Hr), archimedean.Qle; apply (Qle_trans _ _ _ (Q.le_min_r _ _)), Q.le_min_l).
  assert (R4 : abs (y - x) <= inject_Q cr)
    by (apply (le_trans _ _ _ Hr), archimedean.Qle; apply (Qle_trans _ _ _ (Q.le_min_r _ _)), Q.le_min_r).
  assert (Ee : inject_Q e == inject_Q (e3 + e3 + e3)) by (apply iq_eq; unfold e3; ring).
  assert (Sc : inject_Q e3 * abs (y - x) <= inject_Q e * abs (y - x)).
  { rewrite (mulC (inject_Q e3)), (mulC (inject_Q e)). apply mul_le_compat_pos; [apply abs_nonneg|].
    apply archimedean.Qle. unfold e3. lra. }
  assert (Sp : vscale (y - x) (f' x) == vscale ((b - x) + (y - b)) (f' x)) by (apply vscale_proper; [ring|reflexivity]).
  apply (le_cases x b); intros Xb; apply (le_cases y b); intros Yb.
  - apply (le_trans _ _ _ (Sl x y (conj X0 Xb) (conj Y0 Yb) R1)). exact Sc.
  - (* x <= b <= y *)
    rewrite Sp, (glue_split (f x) (f y) (f b)), Ee.
    assert (Bx : abs (b - x) <= abs (y - x)).
    { rewrite !abs_le_sub; auto; [|apply (le_trans _ _ _ Xb Yb)]. apply le_plus_compat. auto. }
    assert (By : abs (y - b) <= abs (y - x)).
    { rewrite (abs_le_sub b y), (abs_le_sub x y) by (auto; apply (le_trans _ _ _ Xb Yb)).
      apply sub_le. setoid_replace (y - x - (y - b)) with (b - x) by ring. apply sub_nonneg. auto. }
    apply glue_bound; auto.
    + apply (le_trans _ _ _ (Sl x b (conj X0 Xb) (conj (le_trans _ _ _ X0 Xb) (le_refl _))
                                (le_trans _ _ _ Bx R1))).
      apply mul_le_compat_pos; auto.
    + apply (le_trans _ _ _ (Sr b y (conj (le_refl _) (le_trans _ _ _ Yb Y1)) (conj Yb Y1)
                                (le_trans _ _ _ By R2))).
      apply mul_le_compat_pos; auto.
    + rewrite norm_vsub_sym. apply Cl; auto; [split; auto|]. rewrite <- (abs_le_sub x b Xb). apply (le_trans _ _ _ Bx R3).
  - (* y <= b <= x *)
    rewrite Sp, (glue_split (f x) (f y) (f b)), Ee.
    assert (Bx : abs (b - x) <= abs (y - x)).
    { rewrite (abs_sym b x), (abs_sym y x), !abs_le_sub; auto; [|apply (le_trans _ _ _ Yb Xb)].
      apply sub_le. setoid_replace (x - y - (x - b)) with (b - y) by ring. apply sub_nonneg. auto. }
    assert (By : abs (y - b) <= abs (y - x)).
    { rewrite (abs_sym y b), (abs_sym y x), !abs_le_sub; auto; [|apply (le_trans _ _ _ Yb Xb)].
      apply le_plus_compat. auto. }
    apply glue_bound; auto.
    + apply (le_trans _ _ _ (Sr x b (conj Xb X1) (conj (le_refl _) (le_trans _ _ _ Xb X1))
                                (le_trans _ _ _ Bx R2))).
      apply mul_le_compat_pos; auto.
    + apply (le_trans _ _ _ (Sl b y (conj (le_trans _ _ _ Y0 Yb) (le_refl _)) (conj Y0 Yb)
                                (le_trans _ _ _ By R1))).
      apply mul_le_compat_pos; auto.
    + rewrite norm_vsub_sym. apply Cr; auto; [split; auto|]. rewrite <- (abs_le_sub b x Xb).
      rewrite <- abs_sym. apply (le_trans _ _ _ Bx R4).
  - apply (le_trans _ _ _ (Sr x y (conj Xb X1) (conj Yb Y1) R2)). exact Sc.
Qed.

(* two solutions of y' = F(y) on [a, b] and on [b, c] that agree at b, glued into one
   solution on [a, c] by projecting the time onto [a, b] and onto [b, c]; this needs no case
   distinction on t *)
Definition glue (y1 y2 : R -> E) (a b c t : R) : E :=
  vsub (vadd (y1 (a + interval_proj (b - a) (t - a))) (y2 (b + interval_proj (c - b) (t - b)))) (y1 b).

(* a rational 0 < h <= b - a gives a < b *)
Lemma gap_lt (x y : R) (h : Q) : Qlt 0 h -> inject_Q h <= y - x -> CRlt CR x y.
Proof.
  intros H0 L. apply (CRle_lt_trans _ (x + inject_Q 0)).
  - change (x <= x + inject_Q 0). rewrite Q0, add0. apply le_refl.
  - apply (CRlt_le_trans _ (x + inject_Q h)).
    + apply CRplus_lt_compat_l, CR_of_Q_lt, H0.
    + change (x + inject_Q h <= y). setoid_replace y with (x + (y - x)) at 1 by ring.
      apply le_le_plus_le; [apply le_refl|exact L].
Qed.

(* a < b gives a rational 0 < h <= b - a *)
Lemma lt_gap (x y : R) : CRlt CR x y -> {h : Q | Qlt 0 h /\ inject_Q h <= y - x}.
Proof.
  intros L. destruct (CR_Q_dense CR x y L) as [q1 [X1 Y1]].
  destruct (CR_Q_dense CR x (CR_of_Q CR q1) X1) as [q0 [X0 Q01]].
  assert (P : Qlt q0 q1) by (apply (lt_CR_of_Q CR); exact Q01).
  exists (q1 - q0)%Q. split; [lra|].
  assert (E1 : inject_Q (q1 - q0) == inject_Q q1 - inject_Q q0).
  { assert (E2 : inject_Q (q1 - q0) + inject_Q q0 == inject_Q q1) by (rewrite <- archimedean.Qplus; apply iq_eq; ring).
    setoid_replace (inject_Q (q1 - q0)) with (inject_Q (q1 - q0) + inject_Q q0 - inject_Q q0) by ring. rewrite E2. reflexivity. }
  rewrite E1. apply le_le_plus_le; [apply CRlt_asym, Y1|]. apply le_opp. apply CRlt_asym, X0.
Qed.

Theorem ode_glue (F : E -> E) (F_proper : forall u w, u == w -> F u == F w) (y1 y2 : R -> E) a b c :
  CRlt CR a b -> CRlt CR b c ->
  ode_solution F a b y1 -> ode_solution F b c y2 -> y1 b == y2 b ->
  ode_solution F a c (glue y1 y2 a b c) *
  ((forall t, in_interval a b t -> glue y1 y2 a b c t == y1 t) /\
   (forall t, in_interval b c t -> glue y1 y2 a b c t == y2 t)).
Proof.
  intros Ab Bc D1 D2 E12.
  destruct (lt_gap a b Ab) as [hl [Hl Lab]]. destruct (lt_gap b c Bc) as [hr [Hr Lbc]].
  assert (Pab : 0 <= b - a) by (apply (le_trans _ _ _ (inject_Q_nonneg _ (Qlt_le_weak _ _ Hl)) Lab)).
  assert (Pbc : 0 <= c - b) by (apply (le_trans _ _ _ (inject_Q_nonneg _ (Qlt_le_weak _ _ Hr)) Lbc)).
  assert (Iab : in_interval a b b) by (split; [apply sub_le; auto|apply le_refl]).
  assert (Ibc : in_interval b c b) by (split; [apply le_refl|apply sub_le; auto]).
  assert (GL : forall t, in_interval a b t -> glue y1 y2 a b c t == y1 t).
  { intros t [T0 T1]. unfold glue.
    assert (C1 : interval_proj (b - a) (t - a) == t - a) by (apply interval_proj_id; split; [apply sub_nonneg|apply le_plus_compat]; auto).
    assert (C2 : interval_proj (c - b) (t - b) == 0).
    { apply (interval_proj_low _ Pbc). apply sub_le. setoid_replace (0 - (t - b)) with (b - t) by ring. apply sub_nonneg. auto. }
    assert (A1 : y1 (a + interval_proj (b - a) (t - a)) == y1 t).
    { apply (deriv_proper _ _ _ _ D1); [|split; auto|rewrite C1; ring].
      unfold in_interval. rewrite C1. setoid_replace (a + (t - a)) with t by ring. split; auto. }
    assert (A2 : y2 (b + interval_proj (c - b) (t - b)) == y2 b).
    { apply (deriv_proper _ _ _ _ D2); [|exact Ibc|rewrite C2; ring].
      unfold in_interval. rewrite C2. setoid_replace (b + 0) with b by ring. exact Ibc. }
    rewrite A1, A2, <- E12, vaddC. apply vsub_vadd_l. }
  assert (GR : forall t, in_interval b c t -> glue y1 y2 a b c t == y2 t).
  { intros t [T0 T1]. unfold glue.
    assert (C1 : interval_proj (b - a) (t - a) == b - a) by (apply (interval_proj_high _ Pab); apply le_plus_compat; auto).
    assert (C2 : interval_proj (c - b) (t - b) == t - b) by (apply interval_proj_id; split; [apply sub_nonneg|apply le_plus_compat]; auto).
    assert (A1 : y1 (a + interval_proj (b - a) (t - a)) == y1 b).
    { apply (deriv_proper _ _ _ _ D1); [|exact Iab|rewrite C1; ring].
      unfold in_interval. rewrite C1. setoid_replace (a + (b - a)) with b by ring. exact Iab. }
    assert (A2 : y2 (b + interval_proj (c - b) (t - b)) == y2 t).
    { apply (deriv_proper _ _ _ _ D2); [|split; auto|rewrite C2; ring].
      unfold in_interval. rewrite C2. setoid_replace (b + (t - b)) with t by ring. split; auto. }
    rewrite A1, A2. apply vsub_vadd_l. }
  assert (Dl : ode_solution F a b (glue y1 y2 a b c)).
  { refine (is_derivative_ext_on _ _ _ _ _ _ _ _ D1); intros t T; [symmetry; apply GL, T|apply F_proper; symmetry; apply GL, T]. }
  assert (Dr : ode_solution F b c (glue y1 y2 a b c)).
  { refine (is_derivative_ext_on _ _ _ _ _ _ _ _ D2); intros t T; [symmetry; apply GR, T|apply F_proper; symmetry; apply GR, T]. }
  split; [|split; auto].
  apply (deriv_glue _ _ a b c Dl Dr).
  - intros e He. apply (deriv_cont_end _ _ _ _ Dl hl); auto.
  - intros e He. apply (deriv_cont_start _ _ _ _ Dr hr); auto.
Defined.
End General.
End Glue.

Section Run.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing2: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
(* the state space: a complete normed algebra E *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

(* a rational lower bound of the step size: r = 1 / (4 R) >= 1 / (4 (upper R + 1)),
   for the weight exponent kw *)
Definition rad_lower kw y : Q := Qinv (4 * qnat (S (upper (Rb d p y (qpow 2 kw))))).

Lemma rad_lower_pos kw y : Qlt 0 (rad_lower kw y).
Proof. apply Qinv_lt_0_compat. rewrite qnat_S. pose proof (qnat_nonneg (upper (Rb d p y (qpow 2 kw)))). lra. Qed.

Lemma rad_lower_le kw y : inject_Q (rad_lower kw y) <= rad d p y (qpow 2 kw).
Proof.
  set (u := upper (Rb d p y (qpow 2 kw))). set (N := inject_Q (qnat (S u))).
  assert (RN : Rb d p y (qpow 2 kw) <= N).
  { apply (le_trans _ _ _ (upper_spec _)). fold u. rewrite ntimes_spec, mul1, embNatQ.
    apply archimedean.Qle. change (qnat u <= qnat (S u))%Q. rewrite qnat_S. lra. }
  assert (F0 : (0 : R) <= inject_Q 4) by (apply inject_Q_nonneg; discriminate).
  assert (R0 : 0 <= inject_Q 4 * rad d p y (qpow 2 kw)) by (apply mul_pos_pos; [exact F0|apply (rad_nonneg d p y (qpow 2 kw))]).
  assert (One : 1 <= inject_Q 4 * rad d p y (qpow 2 kw) * N).
  { pose proof (rad_spec d p y (qpow 2 kw)) as E0.
    apply (le_trans _ (inject_Q 4 * rad d p y (qpow 2 kw) * Rb d p y (qpow 2 kw))).
    - setoid_replace (inject_Q 4 * rad d p y (qpow 2 kw) * Rb d p y (qpow 2 kw)) with (inject_Q 4 * Rb d p y (qpow 2 kw) * rad d p y (qpow 2 kw)) by ring.
      rewrite E0. apply le_refl.
    - apply mul_le_compat_pos; auto. }
  assert (I0 : 0 <= inject_Q (rad_lower kw y)) by (apply inject_Q_nonneg, Qlt_le_weak, rad_lower_pos).
  assert (Einv : inject_Q (rad_lower kw y) * (inject_Q 4 * N) == 1).
  { unfold N. rewrite <- Q1, <- !archimedean.Qmult. apply iq_eq. unfold rad_lower.
    rewrite Qmult_comm. apply Qmult_inv_r. intro Z. rewrite qnat_S in Z. fold u in Z. pose proof (qnat_nonneg u). lra. }
  apply (le_trans _ (inject_Q (rad_lower kw y) * (inject_Q 4 * rad d p y (qpow 2 kw) * N))).
  - setoid_replace (inject_Q (rad_lower kw y)) with (inject_Q (rad_lower kw y) * 1) at 1 by ring. apply mul_le_compat_pos; auto.
  - setoid_replace (inject_Q (rad_lower kw y) * (inject_Q 4 * rad d p y (qpow 2 kw) * N)) with (rad d p y (qpow 2 kw) * (inject_Q (rad_lower kw y) * (inject_Q 4 * N))) by ring.
    rewrite Einv, mul1. apply le_refl.
Qed.

(* the run: points pt k, step sizes h k, weight exponents ks k; valid for the steps k < n *)
Variables (pt : nat -> E^(S d)) (hs : nat -> Q) (ks : nat -> nat) (n : nat).
Definition h k := inject_Q (hs k).
Hypothesis hs_pos : forall k, (k < n)%nat -> Qlt 0 (hs k).
Hypothesis h_rad : forall k, (k < n)%nat -> h k <= rad d p (pt k) (qpow 2 (ks k)).
Hypothesis pt_next : forall k i, (k < n)%nat -> (i <= d)%nat ->
  tuple_nth i (Ysol d p (pt k) (qpow 2 (ks k)) (h k)) 0 == tuple_nth i (pt (S k)) 0.

Lemma h_nonneg k : (k < n)%nat -> 0 <= h k.
Proof. intros K. apply inject_Q_nonneg, Qlt_le_weak, hs_pos, K. Qed.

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

(* the step from (s, pt k) solves the ODE on [s, s + h k] and ends at pt (k + 1) *)
Lemma step_ode k s : (k < n)%nat -> ode_solution (poly_field p) s (s + h k) (step_solution d p (ks k) s (pt k)).
Proof.
  intros K. apply poly_solution. intros i Hi.
  apply (is_derivative_restrict _ _ s (s + rad d p (pt k) (qpow 2 (ks k)))); [apply le_refl| |apply step_solution_deriv_step, Hi].
  apply le_le_plus_le; [apply le_refl|apply h_rad, K].
Defined.

Lemma step_end k s : (k < n)%nat -> step_solution d p (ks k) s (pt k) (s + h k) == pt (S k).
Proof.
  intros K. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. unfold step_solution.
  rewrite <- (pt_next k i K ltac:(lia)). unfold Ysol.
  rewrite (sol_proper d p (pt k) (qpow 2 (ks k)) (s + h k - s) (h k)) by ring. reflexivity.
Qed.

(* the run of m steps from step k at time s: the steps glued one after the other *)
Fixpoint run_curve m k s : R -> E^(S d) :=
  match m with
  | O => fun _ => pt k
  | S O => fun t => step_solution d p (ks k) s (pt k) (s + interval_proj (h k) (t - s))
  | S m' => glue (step_solution d p (ks k) s (pt k)) (run_curve m' (S k) (s + h k)) s (s + h k) (run_end m' (S k) (s + h k))
  end.

(* it solves the ODE on [s, end of the run] and passes through the points of the run *)
Theorem run_curve_ode m : forall k s, (k + S m <= n)%nat ->
  ode_solution (poly_field p) s (run_end (S m) k s) (run_curve (S m) k s) *
  (forall j, (j <= S m)%nat -> run_curve (S m) k s (run_end j k s) == pt (k + j)).
Proof.
  induction m as [|m IH]; intros k s K.
  - assert (Hk : (k < n)%nat) by lia. pose proof (step_ode k s Hk) as D.
    assert (C : forall t, in_interval s (s + h k) t -> s + interval_proj (h k) (t - s) == t).
    { intros t [T0 T1]. rewrite interval_proj_id; [ring|]. split; [apply sub_nonneg, T0|]. apply sub_le.
      setoid_replace (h k - (t - s)) with (s + h k - t) by ring. apply sub_nonneg, T1. }
    assert (Is : in_interval s (s + h k) s) by (split; [apply le_refl|apply le_add_h, Hk]).
    assert (Ie : in_interval s (s + h k) (s + h k)) by (split; [apply le_add_h, Hk|apply le_refl]).
    assert (V : forall t, in_interval s (s + h k) t -> run_curve 1 k s t == step_solution d p (ks k) s (pt k) t).
    { intros t T. cbn [run_curve]. apply (deriv_proper _ _ _ _ D); [|exact T|apply C, T].
      unfold in_interval. rewrite (C t T). exact T. }
    split.
    + cbn [run_end]. refine (is_derivative_ext_on _ _ _ _ _ _ _ _ D); intros t T;
        [symmetry; apply V, T|apply (poly_field_proper p); symmetry; apply V, T].
    + intros [|[|j]] J; [|cbn [run_end]|lia].
      * rewrite Nat.add_0_r. cbn [run_end]. rewrite (V s Is). apply step_solution_start.
      * rewrite (V _ Ie), step_end by exact Hk. rewrite Nat.add_1_r. reflexivity.
  - assert (Hk : (k < n)%nat) by lia. pose proof (step_ode k s Hk) as D1.
    destruct (IH (S k) (s + h k) ltac:(lia)) as [D2 P2].
    set (b := s + h k) in *. set (c := run_end (S m) (S k) b).
    assert (Lb : inject_Q (hs k) <= b - s) by (unfold b; setoid_replace (s + h k - s) with (h k) by ring; apply le_refl).
    assert (Lc : inject_Q (hs (S k)) <= c - b).
    { unfold c. change (run_end (S m) (S k) b) with (run_end m (S (S k)) (b + h (S k))).
      apply (le_trans _ (h (S k))); [apply le_refl|]. apply sub_le.
      setoid_replace (run_end m (S (S k)) (b + h (S k)) - b - h (S k)) with (run_end m (S (S k)) (b + h (S k)) - (b + h (S k))) by ring.
      apply sub_nonneg, run_end_ge. lia. }
    assert (E12 : step_solution d p (ks k) s (pt k) b == run_curve (S m) (S k) b b).
    { unfold b. rewrite step_end by exact Hk. symmetry.
      transitivity (pt (S k + 0)); [exact (P2 0%nat ltac:(lia))|rewrite Nat.add_0_r; reflexivity]. }
    destruct (ode_glue (poly_field p) (poly_field_proper p) (step_solution d p (ks k) s (pt k)) (run_curve (S m) (S k) b)
                s b c (gap_lt _ _ _ (hs_pos k Hk) Lb) (gap_lt _ _ _ (hs_pos (S k) ltac:(lia)) Lc) D1 D2 E12) as [DG [GL GR]].
    change (run_curve (S (S m)) k s) with (glue (step_solution d p (ks k) s (pt k)) (run_curve (S m) (S k) b) s b c).
    split; [exact DG|]. intros [|j] J.
    + rewrite Nat.add_0_r. change (run_end 0 k s) with s. rewrite GL; [apply step_solution_start|].
      split; [apply le_refl|apply le_add_h, Hk].
    + change (run_end (S j) k s) with (run_end j (S k) b).
      assert (Ec : c = run_end (S m - j) (S k + j) (run_end j (S k) b)) by (unfold c; rewrite <- run_end_app; f_equal; lia).
      rewrite GR.
      * replace (k + S j)%nat with (S k + j)%nat by lia. apply P2. lia.
      * split; [apply run_end_ge; lia|]. rewrite Ec. apply run_end_ge. lia.
Defined.

Lemma run_curve_points_le m t0 : (m <= n)%nat -> forall k, (k <= m)%nat -> run_curve m 0 t0 (run_end k 0 t0) == pt k.
Proof.
  intros M k K. destruct m as [|m].
  - assert (k = 0%nat) by lia. subst k. reflexivity.
  - exact (snd (run_curve_ode m 0 t0 ltac:(lia)) k K).
Qed.

(* the run of n steps from (t0, pt 0): run_curve n 0 t0 passes through all points
   (run_end k 0 t0, pt k) and solves y' = p(y) on [t0, run_end n 0 t0] *)
Theorem run_curve_points t0 k : (k <= n)%nat -> run_curve n 0 t0 (run_end k 0 t0) == pt k.
Proof. apply run_curve_points_le, Nat.le_refl. Qed.

Theorem run_curve_deriv t0 : (0 < n)%nat -> ode_solution (poly_field p) t0 (run_end n 0 t0) (run_curve n 0 t0).
Proof.
  intros N. assert (En : n = S (n - 1)) by lia. rewrite En.
  exact (fst (run_curve_ode (n - 1) 0 t0 ltac:(lia))).
Defined.
End Run.
