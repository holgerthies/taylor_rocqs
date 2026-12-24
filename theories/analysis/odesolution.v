(* Solutions of ODEs: definition, gluing of two solutions, and uniqueness. *)
From Stdlib Require Import Classes.CRelationClasses QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers polynomial normedspace derivative powerseries.

(* Solutions of ordinary differential equations y' = F(y) for a right-hand side
   F : E -> E, with time in a normed algebra K acting on the normed space E (real time on an
   interval as the main instance), and the polynomial right-hand sides on E^d for a
   normed algebra E used by the solver. *)
Section ODESolution.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

(* y solves y' = F(y) on a domain D of a normed algebra K acting on E *)
Definition ode_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}
  (D : K -> Prop) (F : E -> E) (y : K -> E) : Type :=
  is_derivative_on D y (fun t => F (y t)).

(* y solves y' = F(y), y(t0) = y0 on D, for a given t0 in D *)
Definition ivp_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedSpace (CR := CR) E} `{!NormedModule K E}
  (D : K -> Prop) (F : E -> E) (t0 : K) (y0 : E) (y : K -> E) : Type :=
  (y t0 == y0) * ode_solution_on D F y.

(* real time: y solves y' = F(y) on [a, b] *)
Definition ode_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (a b : R) (y : R -> E) : Type :=
  ode_solution_on (NormedModule0 := scalar_module) (in_interval a b) F y.

(* y solves y' = F(y), y(t0) = y0 on [t0, t1] *)
Definition ivp_solution {E} `{NormedSpace (CR := CR) E} (F : E -> E) (t0 : R) (y0 : E) (t1 : R) (y : R -> E) : Type :=
  ivp_solution_on (NormedModule0 := scalar_module) (in_interval t0 t1) F t0 y0 y.

Lemma solution_restrict {E} `{NormedSpace (CR := CR) E} (F : E -> E) a b a' b' y :
  a <= a' -> b' <= b -> ode_solution F a b y -> ode_solution F a' b' y.
Proof. apply is_derivative_restrict. Qed.

(* a solution stays one for an equal right-hand side, an equal initial value and a
   shorter interval *)
Lemma ivp_solution_change {E} `{NormedSpace (CR := CR) E} (F G : E -> E) t0 y0 y0' t1 t1' y :
  (forall x, F x == G x) -> y0 == y0' -> t1' <= t1 -> ivp_solution F t0 y0 t1 y -> ivp_solution G t0 y0' t1' y.
Proof.
  intros FG Y0 T [I D]. split; [rewrite I; exact Y0|].
  apply (is_derivative_ext y (fun t => F (y t))); [reflexivity|intros; apply FG|].
  apply (is_derivative_restrict _ _ t0 t1); auto. apply le_refl.
Qed.

(* the right-hand side given by polynomials p_0, ..., p_(d-1) over a semiring A *)
Definition poly_field {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) (x : A^d) : A^d := tuple_map (fun q => q.[x]) p.

Lemma poly_field_nth {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x i : (i < d)%nat ->
  tuple_nth i (poly_field p x) 0 = (tuple_nth i p 0).[x].
Proof. intros Hi. exact (tuple_map_nth (fun q => q.[x]) p i 0 0 Hi). Qed.

Lemma poly_field_proper {A} `{SemiRing A} {d} (p : (@mpoly A d)^d) x y : x == y -> poly_field p x == poly_field p y.
Proof.
  intros Exy. apply (tuple_nth_ext' _ _ 0 0). intros i Hi. rewrite !poly_field_nth by exact Hi.
  apply (pmeval_proper2 (R := A) d (tuple_nth i p 0) (tuple_nth i p 0)); [reflexivity|exact Exy].
Qed.

(* for polynomials over a normed algebra E, the components of a solution on E^(d+1)
   satisfy y_i' = p_i(y), for time in a normed algebra K acting on E *)
Lemma poly_solution_on {K E} `{NormedAlgebra (CR := CR) K} `{NormedAlgebra (CR := CR) E} `{!NormedModule K E}
  {d} (p : (@mpoly E (S d))^(S d)) (D : K -> Prop) y :
  iffT (ode_solution_on D (poly_field p) y)
    (forall i, (i <= d)%nat -> is_derivative_on D (fun t => tuple_nth i (y t) 0) (fun t => (tuple_nth i p 0).[y t])).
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

Lemma poly_solution {E} `{NormedAlgebra (CR := CR) E} {d} (p : (@mpoly E (S d))^(S d)) a b y :
  iffT (ode_solution (poly_field p) a b y)
    (forall i, (i <= d)%nat -> is_derivative (fun t => tuple_nth i (y t) 0) (fun t => (tuple_nth i p 0).[y t]) a b).
Proof. exact (poly_solution_on (NormedModule0 := scalar_module) p (in_interval a b) y). Defined.
End ODESolution.

(* Gluing solutions.
   - deriv_glue: derivatives on [a, b] and [b, c] whose derivatives are continuous at b
     give a derivative on [a, c]; the continuity follows from the uniform derivative
     itself (deriv_cont_end, deriv_cont_start).
   - ode_glue: for a < b < c, two solutions of y' = F(y) on [a, b] and [b, c], E a normed space, that
     agree at b glue to one solution on [a, c]; the time is projected onto [a, b] and onto
     [b, c], so no case distinction on t is needed.
   The case distinctions x <= b or b <= x in the proofs use le_cases (archimedean.v). *)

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

(* Uniqueness of solutions of y' = F(y) on a normed space E for a field F that is
   bounded and Lipschitz on every ball |x| <= B (box_lipschitz): two solutions on [a, b]
   with the same value at a are equal on [a, b] (ode_unique), and the same from b
   (ode_unique_back).  Polynomial fields on E^(d+1) for a normed algebra E are an
   instance (poly_field_lip, solution_unique).  The proof is constructive:
   - a function with |f'| <= C on [x, y] satisfies |f y - f x| <= C (y - x) (mean_value);
   - both solutions are bounded on [a, b] (solution_bound);
   - on a subinterval of length h with L h <= 1/2 the difference e of two solutions that
     agree at its start satisfies |e| <= D 2^-n for every n, so e = 0 (local_unique);
   - [a, b] is covered by finitely many such subintervals (ode_unique);
   - polynomials over a normed algebra are Lipschitz on boxes (poly_lip). *)

Section Lipschitz.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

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
    + rewrite vsub_diag, norm_vzero. apply mul_pos_pos; [apply inject_Q_nonneg, nat_Q_nonneg|auto].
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
      assert (PB : 0 <= inject_Q B) by (apply inject_Q_nonneg; auto).
      assert (P1 : 0 <= inject_Q L1) by (apply inject_Q_nonneg; auto).
      assert (P0 : 0 <= inject_Q L0) by (apply inject_Q_nonneg; auto).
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
        refine (proj2 (lip_spec B (y v) (z v) _ _ _)); [apply inject_Q_nonneg; auto|].
        repeat split; [apply By|apply Bz|apply IHn]; auto. }
      pose proof (mean_value _ _ _ _ (deriv_vsub _ _ _ _ _ Dy Dz) C s u Is (Iab u Iu) (proj1 Iu) HC) as M.
      cbv beta in M. rewrite Es, vsub_diag, vsub_vzero in M.
      apply (le_trans _ _ _ M). apply (le_trans _ (C * inject_Q h)).
      + apply mul_le_compat_pos; [apply mul_pos_pos; apply inject_Q_nonneg; auto; apply lip_nonneg|].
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
  assert (IL : 0 <= inject_Q L) by (apply inject_Q_nonneg, fold_max_nonneg).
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
End Polynomial.
