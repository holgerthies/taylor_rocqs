(*
   Solutions of ODEs: definition and gluing

   Definitions:
     ode_solution_on D F y == y solves y' = F(y) on D
     ivp_solution_on D F t0 y0 y == moreover y(t0) = y0
     ode_solution F a b y, ivp_solution F t0 y0 t1 y == the case of real time on [a, b]
         and [t0, t1]
     poly_field p == the vector field on E^d given by the polynomials p
     glue y1 y2 a b c == y1 on [a, b] and y2 on [b, c]

   Main results:
     deriv_cont_start, deriv_cont_end : a derivative is continuous at the ends of the
         interval
     ode_glue : two solutions on [a, b] and [b, c] that agree at b give a solution on
         [a, c]
     ode_glue_steps : solutions on [t_k, t_(k+1)] for k < n that agree at the common
         points give a solution on [t_0, t_n]
     mean_value_ineq : |f(y) - f(x)| <= C (y - x) if |f'| <= C on [x, y]
     differentiable_bounded : a differentiable function on [a, b] is bounded
     gronwall_zero : if |u'(t)| <= L |u(t)| whenever |u(t)| <= r, and u is zero at one point
         of [a, b], then u is zero on [a, b]
*)
From Stdlib Require Import Classes.CRelationClasses QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers polynomial normedspace derivative powerseries.

Section ODESolution.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

Definition ode_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}
  (D : K -> Prop) (F : E -> E) (y : K -> E) : Type :=
  is_derivative_on D y (fun t => F (y t)).

Definition ivp_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}
  (D : K -> Prop) (F : E -> E) (t0 : K) (y0 : E) (y : K -> E) : Type :=
  (y t0 == y0) * ode_solution_on D F y.

Definition ode_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (a b : R) (y : R -> E) : Type :=
  ode_solution_on (NormedModule0 := scalar_module) (in_interval a b) F y.

Definition ivp_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (t0 : R) (y0 : E) (t1 : R) (y : R -> E) : Type :=
  ivp_solution_on (NormedModule0 := scalar_module) (in_interval t0 t1) F t0 y0 y.

Lemma solution_restrict {E} `{NormedSpace (CR := CR) E} (F : E -> E) a b a' b' y :
  a <= a' -> b' <= b -> ode_solution F a b y -> ode_solution F a' b' y.
Proof. apply is_derivative_restrict. Qed.

Lemma ivp_solution_change {E} `{NormedSpace (CR := CR) E} (F G : E -> E) t0 y0 y0' t1 t1' y :
  (forall x, F x == G x) -> y0 == y0' -> t1' <= t1 -> ivp_solution F t0 y0 t1 y -> ivp_solution G t0 y0' t1' y.
Proof.
  intros FG Y0 T [I D]. split; [rewrite I; exact Y0|].
  apply (is_derivative_ext y (fun t => F (y t))); [intros; reflexivity|intros; apply FG|].
  apply (is_derivative_restrict _ _ t0 t1); auto. apply le_refl.
Qed.

Definition poly_field {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) (x : A^d) : A^d := tuple_map (fun q => q.[x]) p.

Lemma poly_field_nth {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x i : (i < d)%nat ->
  (poly_field p x)\_i = (p\_i).[x].
Proof. intros Hi. exact (tuple_map_nth (fun q => q.[x]) p i 0 0 Hi). Qed.

Lemma poly_field_proper {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x y : x == y -> poly_field p x == poly_field p y.
Proof.
  intros Exy. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite !poly_field_nth by exact Hi.
  apply (pmeval_proper2 (R := A) d (tuple_nth i p 0) (tuple_nth i p 0)); [reflexivity|exact Exy].
Qed.

Lemma ode_solution_on_components {K E} `{NormedAlgebra (CR := CR) K} `{NormedAlgebra (CR := CR) E} `{!NormedModule K E}
  {d} (p : (@mpoly E (S d))^(S d)) (D : K -> Prop) y :
  iffT (ode_solution_on D (poly_field p) y)
    (forall i, (i <= d)%nat -> is_derivative_on D (fun t => (y t)\_i) (fun t => (p\_i).[y t])).
Proof.
  unfold ode_solution_on. split; intros Dy.
  - intros i Hi. pose proof (fst (is_derivative_on_components D y (fun t => poly_field p (y t))) Dy i ltac:(lia)) as Di.
    refine (is_derivative_on_ext D _ _ _ _ _ _ Di); intros t _.
    + rewrite (tuple_nth_default (y t) i vzero 0) by lia. reflexivity.
    + rewrite (tuple_nth_default (poly_field p (y t)) i vzero 0), poly_field_nth by lia. reflexivity.
  - apply (snd (is_derivative_on_components D y (fun t => poly_field p (y t)))). intros i Hi.
    refine (is_derivative_on_ext D _ _ _ _ _ _ (Dy i ltac:(lia))); intros t _.
    + rewrite (tuple_nth_default (y t) i vzero 0) by lia. reflexivity.
    + rewrite (tuple_nth_default (poly_field p (y t)) i vzero 0), poly_field_nth by lia. reflexivity.
Defined.

Lemma ode_solution_components {E} `{NormedAlgebra (CR := CR) E} {d} (p : (@mpoly E (S d))^(S d)) a b y :
  iffT (ode_solution (poly_field p) a b y)
    (forall i, (i <= d)%nat -> is_derivative (fun t => (y t)\_i) (fun t => (p\_i).[y t]) a b).
Proof. exact (ode_solution_on_components (NormedModule0 := scalar_module) p (in_interval a b) y). Defined.
End ODESolution.

(** * Gluing solutions *)

Section Glue.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma abs_le_sub u v : u <= v -> abs (v - u) == v - u.
Proof. intros. apply abs_pos. apply sub_nonneg. auto. Qed.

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

Lemma deriv_diff_bound f f' a b e d (D : deriv_bound f f' a b e d) x y :
  in_interval a b x -> in_interval a b y -> abs (y - x) <= inject_Q d ->
  `|f' y - f' x| * abs (y - x) <= (inject_Q e + inject_Q e) * abs (y - x).
Proof.
  intros Hx Hy Hr. pose proof (deriv_bound_elim _ _ _ _ _ _ D) as D'.
  rewrite (mulC (`|vsub (f' y) (f' x)|)), <- norm_scale, vscale_vsub, (vsub_split _ (vsub (f y) (f x))).
  apply (le_trans _ _ _ (norm_triangle _ _)).
  setoid_replace ((inject_Q e + inject_Q e) * abs (y - x)) with (inject_Q e * abs (y - x) + inject_Q e * abs (y - x)) by ring.
  apply le_le_plus_le; [rewrite norm_vsub_sym; apply (deriv_bound_swap f f' a b e d); auto|apply D'; auto].
Qed.

Lemma deriv_diff_le f f' a b e d (D : deriv_bound f f' a b e d) k u w : Qlt 0 k ->
  in_interval a b u -> in_interval a b w -> inject_Q k <= abs (u - w) ->
  abs (u - w) <= inject_Q d -> `|f' u - f' w| <= inject_Q (e + e).
Proof.
  intros K Hu Hw Lk Ld. rewrite archimedean.Qplus.
  apply (le_div _ _ (abs (u - w)) k); auto. apply (deriv_diff_bound f f' a b e d D); auto.
Qed.

Lemma deriv_cont_end f f' a b (D : is_derivative f f' a b) h e : Qlt 0 h -> Qlt 0 e -> inject_Q h <= b - a ->
  {c : Q | Qlt 0 c /\ forall x, in_interval a b x -> b - x <= inject_Q c -> `|f' x - f' b| <= inject_Q e}.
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
  pose proof (deriv_diff_le f f' a b e' d Dd h' b w P0 B W ltac:(rewrite Ebw; apply le_refl) ltac:(rewrite Ebw; auto)) as S1.
  pose proof (deriv_diff_le f f' a b e' d Dd (h' * Qmake 1 2) x w ltac:(lra) (conj X0 X1) W) as S2.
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
  {c : Q | Qlt 0 c /\ forall x, in_interval a b x -> x - a <= inject_Q c -> `|f' x - f' a| <= inject_Q e}.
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
  { rewrite abs_minus_sym. unfold w. setoid_replace (a + inject_Q h' - a) with (inject_Q h') by ring. apply abs_pos. auto. }
  assert (Exw : abs (x - w) == inject_Q h' - (x - a)).
  { rewrite abs_minus_sym. unfold w. setoid_replace (a + inject_Q h' - x) with (inject_Q h' - (x - a)) by ring. apply abs_pos.
    apply sub_nonneg. apply (le_trans _ _ _ Xa). apply archimedean.Qle. lra. }
  pose proof (deriv_diff_le f f' a b e' d Dd h' a w P0 Aa W ltac:(rewrite Eaw; apply le_refl) ltac:(rewrite Eaw; auto)) as S1.
  pose proof (deriv_diff_le f f' a b e' d Dd (h' * Qmake 1 2) x w ltac:(lra) (conj X0 X1) W) as S2.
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

Lemma glue_split (fx fy fb gx gb : E) (s1 s2 : R) :
  (fy - fx - (s1 + s2) *: gx)%V ==
  (fb - fx - s1 *: gx + (fy - fb - s2 *: gb + s2 *: (gb - gx)))%V.
Proof.
  rewrite vscale_addl, (vsub_split fy fb fx), (vaddC (vsub fy fb)), vsub_vadd. apply vadd_proper; [reflexivity|].
  rewrite vscale_vsub. apply vsub_split.
Qed.

Lemma glue_bound (u v w : E) (t s : R) e : `|u| <= inject_Q e * s -> `|v| <= inject_Q e * s ->
  `|w| <= inject_Q e -> abs t <= s -> 0 <= inject_Q e ->
  `|u + (v + t *: w)| <= inject_Q (e + e + e) * s.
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
     forall x, in_interval a b x -> b - x <= inject_Q cl -> `|f' x - f' b| <= inject_Q e}) ->
  (forall e, Qlt 0 e -> {cr : Q | Qlt 0 cr /\
     forall x, in_interval b c x -> x - b <= inject_Q cr -> `|f' x - f' b| <= inject_Q e}) ->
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
  -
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
  -
    rewrite Sp, (glue_split (f x) (f y) (f b)), Ee.
    assert (Bx : abs (b - x) <= abs (y - x)).
    { rewrite (abs_minus_sym b x), (abs_minus_sym y x), !abs_le_sub; auto; [|apply (le_trans _ _ _ Yb Xb)].
      apply sub_le. setoid_replace (x - y - (x - b)) with (b - y) by ring. apply sub_nonneg. auto. }
    assert (By : abs (y - b) <= abs (y - x)).
    { rewrite (abs_minus_sym y b), (abs_minus_sym y x), !abs_le_sub; auto; [|apply (le_trans _ _ _ Yb Xb)].
      apply le_plus_compat. auto. }
    apply glue_bound; auto.
    + apply (le_trans _ _ _ (Sr x b (conj Xb X1) (conj (le_refl _) (le_trans _ _ _ Xb X1))
                                (le_trans _ _ _ Bx R2))).
      apply mul_le_compat_pos; auto.
    + apply (le_trans _ _ _ (Sl b y (conj (le_trans _ _ _ Y0 Yb) (le_refl _)) (conj Y0 Yb)
                                (le_trans _ _ _ By R1))).
      apply mul_le_compat_pos; auto.
    + rewrite norm_vsub_sym. apply Cr; auto; [split; auto|]. rewrite <- (abs_le_sub b x Xb).
      rewrite <- abs_minus_sym. apply (le_trans _ _ _ Bx R4).
  - apply (le_trans _ _ _ (Sr x y (conj Xb X1) (conj Yb Y1) R2)). exact Sc.
Qed.

Definition glue (y1 y2 : R -> E) (a b c t : R) : E :=
  (y1 (a + interval_proj (b - a) (t - a))%alg + y2 (b + interval_proj (c - b) (t - b))%alg - y1 b)%V.

Lemma gap_lt (x y : R) (h : Q) : Qlt 0 h -> inject_Q h <= y - x -> CRlt CR x y.
Proof.
  intros H0 L. apply (CRle_lt_trans _ (x + inject_Q 0)).
  - change (x <= x + inject_Q 0). rewrite Q0, add0. apply le_refl.
  - apply (CRlt_le_trans _ (x + inject_Q h)).
    + apply CRplus_lt_compat_l, CR_of_Q_lt, H0.
    + change (x + inject_Q h <= y). setoid_replace y with (x + (y - x)) at 1 by ring.
      apply le_le_plus_le; [apply le_refl|exact L].
Qed.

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
  { refine (is_derivative_ext _ _ _ _ _ _ _ _ D1); intros t T; [symmetry; apply GL, T|apply F_proper; symmetry; apply GL, T]. }
  assert (Dr : ode_solution F b c (glue y1 y2 a b c)).
  { refine (is_derivative_ext _ _ _ _ _ _ _ _ D2); intros t T; [symmetry; apply GR, T|apply F_proper; symmetry; apply GR, T]. }
  split; [|split; auto].
  apply (deriv_glue _ _ a b c Dl Dr).
  - intros e He. apply (deriv_cont_end _ _ _ _ Dl hl); auto.
  - intros e He. apply (deriv_cont_start _ _ _ _ Dr hr); auto.
Defined.

(* solutions on [t_k, t_(k+1)] through the points y_k, y_(k+1) give one solution on [t_0, t_n] *)
Theorem ode_glue_steps (F : E -> E) (F_proper : forall u w, u == w -> F u == F w) (t : nat -> R) (y : nat -> E) n :
  (0 < n)%nat -> (forall k, (k < n)%nat -> CRlt CR (t k) (t (S k))) ->
  (forall k, (k < n)%nat -> { u : R -> E & ode_solution F (t k) (t (S k)) u * ((u (t k) == y k) * (u (t (S k)) == y (S k))) }) ->
  { z : R -> E & ode_solution F (t 0%nat) (t n) z * (forall k, (k <= n)%nat -> z (t k) == y k) }.
Proof.
  intros N Lt U. destruct n as [|n]; [lia|]. clear N.
  assert (Mono : forall m, (m <= n)%nat -> forall k, (k <= m)%nat -> t k <= t m).
  { induction m; intros M k K; [replace k with 0%nat by lia; apply le_refl|].
    destruct (Nat.eq_dec k (S m)) as [->|Ne]; [apply le_refl|].
    apply (le_trans _ _ _ (IHm ltac:(lia) k ltac:(lia))), CRlt_asym, Lt. lia. }
  induction n as [|n IH].
  - destruct (U 0%nat ltac:(lia)) as [u [D [U0 U1]]]. exists u. split; [exact D|].
    intros [|[|k]] K; [exact U0|exact U1|lia].
  - destruct IH as [z [Dz Pz]]; [intros k K; apply Lt; lia|intros k K; apply U; lia|intros m M; apply Mono; lia|].
    destruct (U (S n) ltac:(lia)) as [u [Du [U0 U1]]].
    assert (L0 : CRlt CR (t 0%nat) (t (S n))) by (apply (CRle_lt_trans _ (t n)); [apply Mono; lia|apply Lt; lia]).
    destruct (ode_glue F F_proper z u _ _ _ L0 (Lt (S n) ltac:(lia)) Dz Du) as [D [GL GR]].
    { rewrite U0. apply Pz, le_n. }
    exists (glue z u (t 0%nat) (t (S n)) (t (S (S n)))). split; [exact D|]. intros k K.
    destruct (Nat.eq_dec k (S (S n))) as [->|Ne].
    + rewrite GR; [exact U1|]. split; [apply CRlt_asym, Lt; lia|apply le_refl].
    + rewrite GL; [apply Pz; lia|]. split; apply Mono; lia.
Qed.
End General.
End Glue.

(** * Mean value inequality *)
Section MeanValue.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Section General.
Context {E} `{NormedSpace (CR := CR) E}.

Lemma mean_value_ineq (f f' : R -> E) a b (D : is_derivative f f' a b) (C x y : R) :
  in_interval a b x -> in_interval a b y -> x <= y ->
  (forall s, in_interval x y s -> `|f' s| <= C) -> `|f y - f x| <= C * (y - x).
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
      apply mul_pos_pos; auto. apply inject_Q_nonneg; auto.
    - unfold pt. setoid_replace (y - (x + inject_Q (q j) * (y - x))) with (inject_Q (1 - q j) * (y - x)).
      + apply mul_pos_pos; auto. apply inject_Q_nonneg. specialize (q1 j J). lra.
      + unfold Qminus. rewrite archimedean.Qplus, archimedean.Qneg, Q1. ring. }
  assert (Iab : forall s, in_interval x y s -> in_interval a b s).
  { intros s [S1 S2]. split; [apply (le_trans _ _ _ Ax S1)|apply (le_trans _ _ _ S2 Yb)]. }
  assert (Step : forall j, pt (S j) - pt j == h).
  { intros. unfold pt, h. rewrite (iq_eq _ _ (qS j)), archimedean.Qplus. ring. }
  assert (Pinv : (0 <= 1 / qN)%Q) by (apply Qle_shift_div_l; auto; rewrite Qmult_0_l; discriminate).
  assert (h0 : 0 <= h) by (apply mul_pos_pos; auto; apply inject_Q_nonneg; auto).
  assert (hdel : h <= inject_Q del).
  { unfold h. apply (le_trans _ (inject_Q (1 / qN) * inject_Q U)).
    - apply mul_le_compat_pos; auto. apply inject_Q_nonneg; auto.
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
  apply (le_trans _ (inject_Q eps * inject_Q U)); [apply mul_le_compat_pos; auto; apply inject_Q_nonneg; lra|].
  rewrite <- archimedean.Qmult. apply archimedean.Qle. unfold eps.
  assert (E1 : (eps' / (U + 1) * (U + 1) == eps')%Q) by (field; lra).
  assert (E2 : (0 < eps' / (U + 1))%Q) by (apply Qlt_shift_div_l; lra).
  set (v := (eps' / (U + 1))%Q) in *. clearbody v. nra.
Qed.
End General.
End MeanValue.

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

(** * Functions determined by a bound on the derivative *)
Section Vanish.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E} `{NormedSpace (CR := CR) E}.

Section Cover.
Variables (a b : R).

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
  apply inject_Q_nonneg. apply Qmult_le_0_compat; auto. apply qnat_nonneg.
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

End Cover.

Lemma is_derivative_shift (g g' : R -> E) a r : is_derivative g g' (- r) r ->
  is_derivative (fun s => g (s - a)) (fun s => g' (s - a)) (a - r) (a + r).
Proof.
  intros D eps He. destruct (D eps He) as [del [Hd ms]]. real_bound ms. exists del. split; [exact Hd|].
  apply deriv_bound_intro. intros x y [X0 X1] [Y0 Y1] Hxy.
  assert (I : forall z, a - r <= z -> z <= a + r -> in_interval (- r) r (z - a)).
  { intros z Z0 Z1. split.
    - setoid_replace (- r) with (a - r - a) by ring. apply le_plus_compat. auto.
    - setoid_replace r with (a + r - a) by ring. apply le_plus_compat. auto. }
  assert (Ed : y - a - (x - a) == y - x) by ring.
  pose proof (ms (x - a) (y - a) (I x X0 X1) (I y Y0 Y1) ltac:(rewrite Ed; auto)) as B.
  rewrite Ed in B. exact B.
Qed.

Lemma differentiable_bounded (w w' : R -> E) a b : is_derivative w w' a b ->
  exists B : Q, (0 <= B)%Q /\ forall t, in_interval a b t -> `|w t| <= inject_Q B.
Proof.
  intros Dw. destruct (Dw 1%Q ltac:(reflexivity)) as [del [D0 Dk]]. real_bound Dk.
  destruct (cover a b del D0) as [N HN].
  set (Bs := fun j => qupper (`|w (a + inject_Q (qnat j * del))| + (`|w' (a + inject_Q (qnat j * del))| + 1) * inject_Q del)).
  set (B := fold_right Qmax 0%Q (map Bs (seq 0 (S N)))). exists B. split; [apply fold_max_nonneg|].
  assert (IB : forall j, (j <= N)%nat -> `|w (a + inject_Q (qnat j * del))| + (`|w' (a + inject_Q (qnat j * del))| + 1) * inject_Q del <= inject_Q B).
  { intros j J. apply (le_trans _ _ _ (qupper_spec _)). apply archimedean.Qle.
    exact (fold_max_ge Bs (seq 0 (S N)) j (in_seq0 j (S N) ltac:(lia))). }
  assert (Dp : 0 <= inject_Q del) by (apply inject_Q_nonneg, Qlt_le_weak, D0).
  assert (Near : forall j t, (j <= N)%nat -> in_interval a b t -> a + inject_Q (qnat j * del) <= t ->
    t - (a + inject_Q (qnat j * del)) <= inject_Q del -> `|w t| <= inject_Q B).
  { intros j t J It Hs Ht. pose proof (IB j J) as Bj. cbv beta in Bj. set (s := a + inject_Q (qnat j * del)) in *.
    apply (le_trans _ (1 * inject_Q del + inject_Q del * `|w' s| + `|w s|));
      [clear Bj|setoid_replace (1 * inject_Q del + inject_Q del * `|w' s| + `|w s|)
         with (`|w s| + (`|w' s| + 1) * inject_Q del) by ring; exact Bj].
    assert (Is : in_interval a b s) by (split; [apply step_point; lra|apply (le_trans _ _ _ Hs (proj2 It))]).
    assert (TS : 0 <= t - s) by (apply sub_nonneg; auto).
    pose proof (Dk s t Is It ltac:(rewrite (abs_pos _ TS); exact Ht)) as M. rewrite (abs_pos _ TS), Q1 in M.
    rewrite (vadd_vsub (w t) (w s)), (vadd_vsub (vsub (w t) (w s)) (vscale (t - s) (w' s))).
    apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le; [|apply le_refl].
    apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le.
    - apply (le_trans _ _ _ M). apply mul_le_compat_pos; [apply le_0_1|exact Ht].
    - rewrite norm_scale, (abs_pos _ TS). apply mul_le_le_compat_pos; auto; [apply norm_nonneg|apply le_refl]. }
  intros t It. assert (C : forall j, (j <= N)%nat -> t <= a + inject_Q (qnat j * del) -> `|w t| <= inject_Q B).
  { induction j; intros J T.
    - assert (Et : t == a) by (apply (start_point a b del); auto).
      assert (E0 : a + inject_Q (qnat 0 * del) == t).
      { rewrite Et. setoid_replace (qnat 0 * del)%Q with 0%Q by (unfold qnat; simpl; ring). rewrite Q0. ring. }
      apply (Near 0%nat t J It); [rewrite E0; apply le_refl|]. rewrite E0. setoid_replace (t - t) with (0 : R) by ring. exact Dp.
    - apply (le_cases t (a + inject_Q (qnat j * del))); [intros T'; apply IHj; [lia|exact T']|].
      intros T'. apply (Near j t); auto; [lia|]. apply step_next. exact T. }
  apply (C N (Nat.le_refl N)), (le_trans _ _ _ (proj2 It) HN).
Qed.

Lemma gronwall_zero (u u' : R -> E) a b (L r : Q) s : is_derivative u u' a b -> (0 <= L)%Q -> (0 < r)%Q ->
  (forall t, in_interval a b t -> `|u t| <= inject_Q r -> `|u' t| <= inject_Q L * `|u t|) ->
  in_interval a b s -> u s == 0%V -> forall t, in_interval a b t -> u t == 0%V.
Proof.
  intros Du HL Hr HD. revert s.
  destruct (Du 1%Q ltac:(reflexivity)) as [del [D0 Dk]]. real_bound Dk.
  set (h := Qmin (Qmin del r) (1 / (2 * (L + 1)))).
  assert (h3 : (0 < 1 / (2 * (L + 1)))%Q) by (apply Qlt_shift_div_l; lra).
  assert (Hh : (0 < h)%Q) by (unfold h; repeat apply Q.min_glb_lt; auto).
  assert (Hdel : (h <= del)%Q) by (unfold h; apply (Qle_trans _ _ _ (Q.le_min_l _ _)), Q.le_min_l).
  assert (Hhr : (h <= r)%Q) by (unfold h; apply (Qle_trans _ _ _ (Q.le_min_l _ _)), Q.le_min_r).
  assert (Lh : (L * h <= Qmake 1 2)%Q).
  { apply (Qle_trans _ (L * (1 / (2 * (L + 1))))); [|apply half_inv; exact HL].
    rewrite !(Qmult_comm L). apply Qmult_le_compat_r; [apply Q.le_min_r|exact HL]. }
  assert (h0 : 0 <= inject_Q h) by (apply inject_Q_nonneg, Qlt_le_weak, Hh).
  (* one step of length h *)
  assert (Step : forall s t, in_interval a b s -> in_interval a b t -> abs (t - s) <= inject_Q h -> u s == 0%V -> u t == 0%V).
  { intros s t Is It Th Us.
    assert (Us' : u' s == 0%V).
    { apply norm_zero, le_anti_sym; [|apply norm_nonneg].
      assert (N0 : `|u s| == 0) by (rewrite Us; apply norm_vzero).
      apply (le_trans _ _ _ (HD s Is ltac:(rewrite N0; apply inject_Q_nonneg; lra))). rewrite N0.
      setoid_replace (inject_Q L * 0) with (0 : R) by ring. apply le_refl. }
    assert (C : forall n v, in_interval a b v -> abs (v - s) <= inject_Q h -> `|u v| <= inject_Q (h * qhalf n)).
    { induction n; intros v Iv Hv.
      - pose proof (Dk s v Is Iv (le_trans _ _ _ Hv (archimedean.Qle _ _ Hdel))) as M.
        rewrite Us, Us', vscale_vzero, !vsub_vzero, Q1 in M.
        apply (le_trans _ _ _ M). setoid_replace (1 * abs (v - s)) with (abs (v - s)) by ring.
        rewrite (iq_eq (h * qhalf 0) h) by (simpl; ring). exact Hv.
      - set (c := inject_Q (h * qhalf n)) in *.
        assert (c0 : 0 <= c) by (apply inject_Q_nonneg; pose proof (qhalf_nonneg n); apply Qmult_le_0_compat; lra).
        assert (cr : c <= inject_Q r).
        { apply archimedean.Qle. pose proof (qhalf_nonneg n). pose proof (qhalf_le n). pose proof (nat_Q_nonneg n).
          assert (P1 : (0 <= qhalf n * inject_Z (Z.of_nat n))%Q) by (apply Qmult_le_0_compat; assumption).
          assert (P2 : (0 <= h * (1 - qhalf n))%Q) by (apply Qmult_le_0_compat; lra). lra. }
        assert (F : inject_Q L * c * inject_Q h <= inject_Q (h * qhalf (S n))).
        { unfold c. rewrite <- !archimedean.Qmult. apply archimedean.Qle. simpl qhalf. pose proof (qhalf_nonneg n).
          set (q := qhalf n) in *. clearbody q h.
          assert (P : (0 <= (h * q) * ((1 # 2) - L * h))%Q) by (apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; lra). lra. }
        assert (Lc : 0 <= inject_Q L * c) by (apply mul_pos_pos; [apply inject_Q_nonneg, HL|exact c0]).
        assert (HC : forall w, in_interval a b w -> abs (w - s) <= inject_Q h -> `|u' w| <= inject_Q L * c).
        { intros w Iw Hw. specialize (IHn w Iw Hw). apply (le_trans _ _ _ (HD w Iw (le_trans _ _ _ IHn cr))).
          apply mul_le_compat_pos; [apply inject_Q_nonneg, HL|exact IHn]. }
        apply (le_cases s v); intros Sv.
        + assert (Pv : 0 <= v - s) by (apply sub_nonneg, Sv). rewrite (abs_pos _ Pv) in Hv.
          pose proof (mean_value_ineq u u' a b Du (inject_Q L * c) s v Is Iv Sv) as M. rewrite Us, vsub_vzero in M.
          apply (le_trans _ _ _ (M ltac:(idtac; intros w [W1 W2]; apply HC;
            [split; [apply (le_trans _ _ _ (proj1 Is) W1)|apply (le_trans _ _ _ W2 (proj2 Iv))]
            |rewrite (abs_pos _ (sub_nonneg _ _ W1)); apply (le_trans _ (v - s)); [apply le_plus_compat, W2|exact Hv]]))).
          apply (le_trans _ (inject_Q L * c * inject_Q h)); [|exact F]. apply mul_le_compat_pos; assumption.
        + assert (Pv : 0 <= s - v) by (apply sub_nonneg, Sv).
          assert (Ab : forall w, w <= s -> abs (w - s) == s - w).
          { intros w Ws. setoid_replace (w - s) with (- (s - w)) by ring. rewrite abs_opp. apply abs_pos, sub_nonneg, Ws. }
          rewrite (Ab v Sv) in Hv.
          pose proof (mean_value_ineq u u' a b Du (inject_Q L * c) v s Iv Is Sv) as M. rewrite Us, norm_vsub_sym, vsub_vzero in M.
          apply (le_trans _ _ _ (M ltac:(idtac; intros w [W1 W2]; apply HC;
            [split; [apply (le_trans _ _ _ (proj1 Iv) W1)|apply (le_trans _ _ _ W2 (proj2 Is))]
            |rewrite (Ab w W2); apply (le_trans _ (s - v)); [|exact Hv]; apply le_le_plus_le; [apply le_refl|apply le_opp, W1]]))).
          apply (le_trans _ (inject_Q L * c * inject_Q h)); [|exact F]. apply mul_le_compat_pos; assumption. }
    apply norm_zero, le_anti_sym; [|apply norm_nonneg]. apply le_closed. intros eps He.
    assert (P : (0 < eps / h)%Q) by (apply Qlt_shift_div_l; lra).
    destruct (qhalf_small _ P) as [N HN]. specialize (HN N (Nat.le_refl N)).
    apply (le_trans _ _ _ (C N t It Th)). rewrite addC, add0. apply archimedean.Qle.
    assert (Eq : (h * (eps / h) == eps)%Q) by (field; lra). rewrite <- Eq. apply Qmult_le_l; [exact Hh|exact HN]. }
  intros s Is Us t It.
  assert (C : forall j t, in_interval a b t -> abs (t - s) <= inject_Q (qnat j * h) -> u t == 0%V).
  { induction j; intros v Iv Hv.
    - apply (Step s v Is Iv); [|exact Us]. apply (le_trans _ _ _ Hv), archimedean.Qle.
      assert (Z0 : (qnat 0 * h == 0)%Q) by (unfold qnat; simpl; ring). rewrite Z0. apply Qlt_le_weak, Hh.
    - (* the point at the fraction q = j / (j + 1) of the way from s to v *)
      set (q := (qnat j / qnat (S j))%Q). pose proof (qnat_nonneg j) as J0.
      assert (SJ : (qnat (S j) == qnat j + 1)%Q) by apply qnat_S.
      assert (Eq : (q * qnat (S j) == qnat j)%Q) by (unfold q; field; lra).
      assert (q0 : (0 <= q)%Q) by (unfold q; apply Qle_shift_div_l; lra).
      assert (q1 : (0 <= 1 - q)%Q) by (assert (q <= 1)%Q by (unfold q; apply Qle_shift_div_r; lra); lra).
      set (w := s + inject_Q q * (v - s)).
      assert (E1 : inject_Q (1 - q) == 1 - inject_Q q) by (unfold Qminus; rewrite archimedean.Qplus, archimedean.Qneg, Q1; reflexivity).
      assert (Iw : in_interval a b w).
      { split; apply sub_le.
        - setoid_replace (w - a) with (inject_Q (1 - q) * (s - a) + inject_Q q * (v - a)) by (unfold w; rewrite E1; ring).
          setoid_replace (0 : R) with (0 + 0 : R) by ring.
          apply le_le_plus_le; apply mul_pos_pos; try (apply inject_Q_nonneg; assumption); apply sub_nonneg; [apply Is|apply Iv].
        - setoid_replace (b - w) with (inject_Q (1 - q) * (b - s) + inject_Q q * (b - v)) by (unfold w; rewrite E1; ring).
          setoid_replace (0 : R) with (0 + 0 : R) by ring.
          apply le_le_plus_le; apply mul_pos_pos; try (apply inject_Q_nonneg; assumption); apply sub_nonneg; [apply Is|apply Iv]. }
      apply (Step w v Iw Iv).
      + setoid_replace (v - w) with (inject_Q (1 - q) * (v - s)) by (unfold w; rewrite E1; ring).
        rewrite abs_mult, (abs_pos _ (inject_Q_nonneg _ q1)).
        apply (le_trans _ _ _ (mul_le_compat_pos (inject_Q_nonneg _ q1) Hv)). rewrite <- archimedean.Qmult. apply archimedean.Qle.
        assert (Eh : ((1 - q) * (qnat (S j) * h) == h)%Q) by (transitivity ((qnat (S j) - q * qnat (S j)) * h)%Q; [ring|rewrite Eq, SJ; ring]).
        rewrite Eh. apply Qle_refl.
      + apply (IHj w Iw). setoid_replace (w - s) with (inject_Q q * (v - s)) by (unfold w; ring).
        rewrite abs_mult, (abs_pos _ (inject_Q_nonneg _ q0)).
        apply (le_trans _ _ _ (mul_le_compat_pos (inject_Q_nonneg _ q0) Hv)). rewrite <- archimedean.Qmult. apply archimedean.Qle.
        assert (Eh : (q * (qnat (S j) * h) == qnat j * h)%Q) by (rewrite Qmult_assoc, Eq; reflexivity).
        rewrite Eh. apply Qle_refl. }
  destruct (cover 0 (abs (t - s)) h Hh) as [N HN]. apply (C N t It). apply (le_trans _ _ _ HN).
  setoid_replace (0 + inject_Q (qnat N * h)) with (inject_Q (qnat N * h) : R) by ring. apply le_refl.
Qed.
End Vanish.
