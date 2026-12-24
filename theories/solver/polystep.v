(* One step of the solver for a polynomial IVP: the step solution and its Taylor polynomial. *)
From Stdlib Require Import Qpower Qround Arith Psatz List Ring ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz formalsolution hurwitzcomp.
Require Import polynomial polyivp normedspace derivative powerseries odesolution germ polygerm germcomp.
Require Import germode.

(* The solver's step for a polynomial IVP  y' = p(y), y(0) = y0  over a complete normed
   algebra E, for any rational radius rho > 0.  The field shifted to y0, fs(x) = p(x + y0),
   is a germ of radius rho with bound qM >= M = max(rho, ||fs||_rho), and the step solution
   is the germ solution of  y' = fs(y), y(0) = 0  (germode.v), valid for
   |t| <= 2 rho / (27 qM).  The step radius rad = rho / (16 M) lies in this interval, since
   qM <= 32/27 M.  The Taylor coefficients coeff j n of this solution are bounded by
   rho Rc^n (poly_coeff_rate), which gives the truncation error.  Over the reals,
   y0 + sol solves the IVP (solution_is_ode) and M is the solver's poly_M (Mw_poly_M). *)
Lemma eval_tuple_rec_nth `{A_semiRing : SemiRing} {n m} (qs : @tuple n (@mpoly A m)) xs j : (j < n)%nat ->
  tuple_nth j (eval_tuple_rec qs xs) 0 == (tuple_nth j qs 0).[xs].
Proof.
  revert j. induction n; intros j J; [lia|].
  destruct (destruct_tuple_cons qs) as [q0 [qs' ->]]. rewrite eval_tuple_rec_cons.
  destruct j.
  - rewrite !tuple_nth_cons_hd. reflexivity.
  - rewrite !tuple_nth_cons_tl. apply IHn. lia.
Qed.

Section Solver.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).
Local Open Scope algebra_scope.

Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (y0 : E^(S d)).
(* the radius of the weighted norm *)
Variable rho : Q.
Context `{rho_pos : !QPos rho}.

Definition fs := shift_mpoly p y0.
(* M = max(rho, weighted l1 norm of fs with weight rho) *)
Definition Mw := max (inject_Q rho) (mpoly_vec_norm (inject_Q rho) fs).
(* the rate Rb = 4 M / rho and the step radius rad = 1/(4 Rb) *)
Definition Rb := inject_Q 4 * Mw * inject_Q (/ rho).
Definition rad := inv_approx (inject_Q 4 * Rb).

Lemma rho_nonneg : 0 <= (inject_Q rho : R).
Proof. apply inject_Q_nonneg, Qlt_le_weak, rho_pos. Qed.

Lemma rho_inv : inject_Q rho * inject_Q (/ rho) == (1 : R).
Proof. rewrite mulC. apply injectQ_inv. apply Qnot_eq_sym, Qlt_not_eq, rho_pos. Qed.

Lemma rho_le_Mw : inject_Q rho <= Mw.
Proof. apply max_le_left. Qed.

Lemma Rb_ge : inject_Q 4 <= Rb.
Proof.
  unfold Rb. rewrite <- (mul1 (inject_Q 4)) at 1. rewrite mulA. apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|].
  rewrite <- rho_inv. rewrite !(mulC _ (inject_Q (/ rho))).
  apply mul_le_compat_pos; [apply inject_Q_nonneg, Qinv_le_0_compat, Qlt_le_weak, rho_pos|apply rho_le_Mw].
Qed.

Lemma four_Rb_ge1 : 1 <= inject_Q 4 * Rb.
Proof.
  apply (le_trans _ (inject_Q 4 * inject_Q 4)).
  - rewrite <- archimedean.Qmult, <- Q1. apply Qle. discriminate.
  - apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply Rb_ge].
Qed.

Lemma rad_spec : inject_Q 4 * Rb * rad == 1.
Proof. apply inv_approx_spec, four_Rb_ge1. Qed.

Lemma rad_nonneg : 0 <= rad.
Proof. apply inv_approx_pos, four_Rb_ge1. Qed.

(* the Hurwitz coefficients (L^n x_j)(0) and Taylor coefficients c_n = (L^n x_j)(0) / n!
   of component j of the solution *)
Definition gcoeff j n : E := (Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0].
Definition coeff j n : E := vscale (![n]) (gcoeff j n).

(* |c_n| <= rho Rc^n with Rc = 27/8 q / rho for a rational q, M <= q <= 32/27 M *)
Lemma M_lt : CRlt CR Mw (inject_Q (Qmake 32 27) * Mw).
Proof.
  pose proof rho_le_Mw as M1.
  apply (CRlt_le_trans _ (Mw + inject_Q (Qmake 5 27 * rho))).
  - apply (CRle_lt_trans _ (Mw + inject_Q 0)); [rewrite Q0, add0; apply le_refl|].
    apply CRplus_lt_compat_l, CR_of_Q_lt. apply Qmult_lt_0_compat; [reflexivity|apply rho_pos].
  - assert (Ec : inject_Q (Qmake 32 27) == (1 + inject_Q (Qmake 5 27) : R)).
    { rewrite <- Q1, <- archimedean.Qplus. apply injectQ_proper. reflexivity. }
    rewrite Ec, archimedean.Qmult. setoid_replace ((1 + inject_Q (Qmake 5 27)) * Mw) with (Mw + inject_Q (Qmake 5 27) * Mw) by ring.
    apply le_le_plus_le; [apply le_refl|]. apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|exact M1].
Qed.

Definition qM : Q := projT1 (CR_Q_dense CR _ _ M_lt).
Definition RcQ : Q := (Qmake 27 8 * qM / rho)%Q.
Definition Rc := inject_Q RcQ.

Lemma qM_spec : Mw <= inject_Q qM /\ inject_Q qM <= inject_Q (Qmake 32 27) * Mw.
Proof. unfold qM; destruct (CR_Q_dense CR _ _ M_lt) as [q [H1 H2]]; split; apply CRlt_asym; assumption. Qed.

Lemma rho_le_qM : (rho <= qM)%Q.
Proof. apply (Qle_of (R := CR)). apply (le_trans _ _ _ rho_le_Mw), qM_spec. Qed.

Lemma qM_pos : (0 < qM)%Q.
Proof. apply (Qlt_le_trans _ rho); [apply rho_pos|apply rho_le_qM]. Qed.

Lemma RcQ_pos : (0 < RcQ)%Q.
Proof.
  unfold RcQ. apply Qlt_shift_div_l; [apply rho_pos|]. rewrite Qmult_0_l.
  apply Qmult_lt_0_compat; [reflexivity|apply qM_pos].
Qed.

Lemma Rc_nonneg : 0 <= Rc.
Proof. apply inject_Q_nonneg, Qlt_le_weak, RcQ_pos. Qed.

Lemma coeff_bound j n : (j < S d)%nat -> `|coeff j n| <= inject_Q rho * npow Rc n.
Proof.
  intros Hj. apply (poly_coeff_rate _ _ _ (inject_Q rho)); [exact Hj|apply rho_pos|apply rho_nonneg|intros m; apply npow_inject_Qpower|apply Qlt_le_weak, qM_pos|].
  apply (le_trans _ Mw); [apply max_le_right|apply qM_spec].
Qed.

Lemma Rc_le_Rb : Rc <= Rb.
Proof.
  unfold Rc, RcQ, Rb. unfold Qdiv. rewrite !archimedean.Qmult.
  rewrite !(mulC _ (inject_Q (/ rho))).
  apply mul_le_compat_pos; [apply inject_Q_nonneg, Qinv_le_0_compat, Qlt_le_weak, rho_pos|].
  apply (le_trans _ (inject_Q (Qmake 27 8) * (inject_Q (Qmake 32 27) * Mw))).
  { apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply qM_spec]. }
  assert (F : inject_Q (Qmake 27 8) * inject_Q (Qmake 32 27) == (inject_Q 4 : R))
    by (rewrite <- archimedean.Qmult; apply injectQ_proper; reflexivity).
  rewrite <- mulA, F. apply le_refl.
Qed.

Lemma rad_Rc : (1 + 1) * (rad * Rc) <= 1.
Proof.
  pose proof rad_spec as Es. pose proof rad_nonneg as R0.
  assert (T0 : 0 <= (1 + 1 : R)) by (rewrite <- Q1, <- archimedean.Qplus; apply inject_Q_nonneg; discriminate).
  apply (le_trans _ ((1 + 1) * (rad * Rb))).
  { apply mul_le_compat_pos; [exact T0|]. apply mul_le_compat_pos; [exact R0|apply Rc_le_Rb]. }
  assert (F : inject_Q 4 == (1 + 1) * (1 + 1 : R)) by (rewrite <- Q1, <- !archimedean.Qplus, <- archimedean.Qmult; apply injectQ_proper; reflexivity).
  rewrite F in Es. apply le_iff_le0.
  setoid_replace (1 - (1 + 1) * (rad * Rb)) with ((1 + 1) * (rad * Rb)) by (rewrite <- Es at 1; ring).
  apply mul_pos_pos; [exact T0|]. apply mul_pos_pos; [exact R0|]. apply (le_trans _ _ _ Rc_nonneg Rc_le_Rb).
Qed.

(* the solution germ: radius 1/(2 Rc) *)
Definition rhoG : Q := (/ (2 * RcQ))%Q.

Lemma rhoG_pos : (0 < rhoG)%Q.
Proof. apply Qinv_lt_0_compat. apply Qmult_lt_0_compat; [reflexivity|apply RcQ_pos]. Qed.

Lemma rhoG_RcQ : Qeq (rhoG / 2 * (4 * RcQ))%Q 1%Q.
Proof. unfold rhoG. field. apply Qnot_eq_sym, Qlt_not_eq, RcQ_pos. Qed.

(* the shifted field as Hurwitz series at 0, a germ of radius rho and bound qM *)
Local Abbreviation T := (derivatives (eval_at (0 : E^(S d))) (S d)).
Definition Fh : H[multi_index (S d), E]^(S d) := tuple_map T fs.

Lemma Fh_l1 i : (i < S d)%nat -> l1_bounded (Fh\_i) rho qM.
Proof.
  intros Hi L HL. unfold Fh. rewrite (tuple_map_nth T fs i 0 0 Hi).
  apply (le_trans _ _ _ (derivatives_l1 d (inject_Q rho) rho (fs\_i) L rho_nonneg (npow_inject_Qpower rho) HL)).
  apply (le_trans _ _ _ (mpoly_vec_norm_nth _ fs i Hi)).
  apply (le_trans _ Mw); [apply max_le_right|apply qM_spec].
Qed.

(* the solution without the initial value, from the germ solution of y' = Fh(y), y(0) = 0 *)
Definition sol (t : R) : E^(S d) := Ypt Fh rho qM rho_pos qM_pos Fh_l1 t.

Local Abbreviation Tm := (inject_Q (tmax rho qM) : R).

Lemma tmax_rhoG : (tmax rho qM == rhoG / 2)%Q.
Proof.
  assert (R0 : (0 < rho)%Q) by apply rho_pos. pose proof qM_pos as M0.
  assert (N1 : ~ (rho == 0)%Q) by (intro Ez; rewrite Ez in R0; discriminate).
  assert (N2 : ~ (qM == 0)%Q) by (intro Ez; rewrite Ez in M0; discriminate).
  unfold tmax, rad_t, rhoG, RcQ. field. auto.
Qed.

(* rad <= rhoG/2: the step radius is in the domain of evaluation *)
Lemma rad_half : rad <= inject_Q (rhoG / 2).
Proof.
  assert (Ef : inject_Q (rhoG / 2) * (inject_Q 4 * Rc) == 1).
  { unfold Rc. rewrite <- !archimedean.Qmult, <- Q1. apply injectQ_proper. apply rhoG_RcQ. }
  assert (H0 : 0 <= inject_Q (rhoG / 2) : Prop) by (apply inject_Q_nonneg, Qle_shift_div_l; [reflexivity|rewrite Qmult_0_l; apply Qlt_le_weak, rhoG_pos]).
  setoid_replace rad with (rad * (inject_Q (rhoG / 2) * (inject_Q 4 * Rc))) by (rewrite Ef; ring).
  apply (le_trans _ (rad * (inject_Q (rhoG / 2) * (inject_Q 4 * Rb)))).
  - apply mul_le_compat_pos; [apply rad_nonneg|]. apply mul_le_compat_pos; [exact H0|].
    apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply Rc_le_Rb].
  - setoid_replace (rad * (inject_Q (rhoG / 2) * (inject_Q 4 * Rb))) with (inject_Q (rhoG / 2) * (inject_Q 4 * Rb * rad)) by ring.
    rewrite rad_spec, mul1. apply le_refl.
Qed.

Lemma rad_tmax : rad <= Tm.
Proof. rewrite (iq_eq _ _ tmax_rhoG). apply rad_half. Qed.

Lemma rad_interval t : in_interval (- rad) rad t -> in_interval (- Tm) Tm t.
Proof.
  intros [A B]. split; [|exact (le_trans _ _ _ B rad_tmax)].
  apply (le_trans _ (- rad)); [apply le_opp, rad_tmax|exact A].
Qed.

(* the Hurwitz coefficients of the solution component j are the solver's gcoeff j *)
Lemma tau_var j n : (j < S d)%nat ->
  taylor_map (lie_deriv Fh) hurwitz_const (hurwitz_var j) n == gcoeff j n.
Proof.
  intros Hj. pose proof (eval_at_hom (K := E) (0 : E^(S d))) as Hev. unfold taylor_map, hurwitz_const.
  assert (Ei : Nat.iter n (lie_deriv Fh) (hurwitz_var j) == Nat.iter n (lie_deriv Fh) (T (poly_comp1 j)))
    by (apply (iter_proper (lie_deriv Fh) (D_derivation := lie_deriv_derivation Fh)); symmetry; apply derivatives_var, Hj).
  rewrite (Ei idx0). unfold Fh. rewrite <- (derivatives_iter (eval_at 0) (S d) fs (poly_comp1 j) n idx0).
  rewrite (derivatives_idx0 (eval_at 0) (ev_hom := Hev) (S d)). reflexivity.
Qed.

Lemma sol_nth j t : (j < S d)%nat -> tuple_nth j (sol t) vzero = Yv Fh rho qM rho_pos qM_pos Fh_l1 j t.
Proof. intros Hj. exact (Ypt_nth Fh rho qM rho_pos qM_pos Fh_l1 j t Hj). Qed.

(* the terms c_n t^n of the Taylor series of component j *)
Lemma tterm_gcoeff j t n : tterm (K_act := scalar_module) (gcoeff j) t n == vscale (npow t n) (coeff j n).
Proof. rewrite tterm_real. unfold coeff. apply vscale_mul. Qed.

Lemma sol_proper t1 t2 : t1 == t2 -> sol t1 == sol t2.
Proof.
  intros Et. apply (tuple_nth_ext' _ _ vzero vzero). intros j Hj. rewrite !sol_nth by exact Hj.
  unfold Yv. destruct (lt_dec j (S d)) as [Hj'|]; [|reflexivity].
  apply germ_eval_time_proper, sym_proj_proper, Et.
Qed.

(* the germ F_i at x is fs_i(x) *)
Lemma F_germ_eval i Hi (x : E^(S d)) Hx :
  germ_eval (F_germ Fh rho qM rho_pos Fh_l1 i Hi) x Hx == (tuple_nth i fs 0).[x].
Proof.
  apply (poly_germ_eval d). intros a. cbn [F_germ germ_coeffs]. unfold Fh.
  rewrite (tuple_map_nth T fs i 0 0 Hi). reflexivity.
Qed.

(* the solution y = y0 + sol of  y' = p(y), y(0) = y0 *)
Definition Ysol t : E^(S d) := y0 + sol t.

Lemma Ysol_nth t i : (i < S d)%nat -> (Ysol t) \_ i == y0 \_ i + (sol t) \_ i.
Proof. intros Hi. apply vec_plus_spec, Hi. Qed.

Lemma fs_eval i (x : E^(S d)) : (i <= d)%nat -> (tuple_nth i fs 0).[x] == (tuple_nth i p 0).[y0 + x].
Proof.
  intros Hi. unfold fs, shift_mpoly. destruct seq_to_tuple as [z Hz].
  rewrite (tuple_map_nth _ _ _ _ 0) by lia. rewrite mpoly_composition_spec.
  apply (pmeval_proper2 _ _ _ (reflexivity _)). apply (tuple_nth_ext' _ _ 0 0). intros m Hm.
  rewrite eval_tuple_rec_nth, Hz by auto. rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval.
  rewrite vec_plus_spec by auto. ring.
Qed.

(* Time in a normed algebra K acting on E: on the ball |t| <= T, any Y agreeing with the
   germ solution gives the Taylor series, the truncation error and the IVP for y0 + Y. *)
Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Variable Y : Time -> E^(S d).
Hypothesis HY : forall t, `|t| <= inject_Q (tmax rho qM) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm Fh rho qM rho_pos qM_pos Fh_l1 j Hj) (time_point t) Hx.

(* the Taylor series of component j converges to Y_j(t) *)
Lemma step_series j t : (j < S d)%nat -> `|t| <= inject_Q (tmax rho qM) ->
  vconverges_to (vsum (tterm (gcoeff j) t)) (tuple_nth j (Y t) vzero).
Proof.
  intros Hj Ht eps He.
  destruct (geo_converges _ _ _ _ (ball_geo Fh rho qM rho_pos qM_pos Fh_l1 Y HY j Hj t Ht) eps He) as [N0 HN].
  exists N0. intros N HN'. specialize (HN N HN').
  rewrite (vsum_ext _ (tterm (gcoeff j) t)) in HN; [exact HN|].
  intros n _. apply tterm_proper. intros m. apply tau_var, Hj.
Qed.

(* truncation error: with |t| Rc <= th and 2 th <= 1 the first N terms are within 2 rho th^N *)
Lemma step_tail t (th : R) N j : (j < S d)%nat -> `|t| <= inject_Q (tmax rho qM) -> 0 <= th -> (1 + 1) * th <= 1 ->
  `|t| * Rc <= th -> `|vsub (tuple_nth j (Y t) vzero) (vsum (tterm (gcoeff j) t) N)| <= (1 + 1) * inject_Q rho * npow th N.
Proof.
  intros Hj Ht T0 T1 Tt. apply (series_geometric_tail _ _ (inject_Q rho) th N T0 T1); [|apply step_series; assumption].
  intros n. apply (le_trans _ _ _ (tterm_norm _ _ _)).
  apply (le_trans _ (npow (`|t|) n * (inject_Q rho * npow Rc n))).
  { setoid_replace (npow (`|t|) n * ![n] * `|gcoeff j n|) with (npow (`|t|) n * (![n] * `|gcoeff j n|)) by ring.
    apply mul_le_compat_pos; [apply npow_pos, norm_nonneg|].
    pose proof (coeff_bound j n Hj) as B. unfold coeff in B. rewrite norm_scale, (abs_pos (![n])) in B by apply invfact_pos.
    exact B. }
  setoid_replace (npow (`|t|) n * (inject_Q rho * npow Rc n)) with (inject_Q rho * npow (`|t| * Rc) n) by (rewrite npow_mult; ring).
  apply mul_le_compat_pos; [apply rho_nonneg|].
  apply npow_monotone; [apply mul_pos_pos; [apply norm_nonneg|apply Rc_nonneg]|exact Tt].
Qed.

(* y0 + Y solves y' = p(y) on the ball *)
Theorem step_solution_on : ode_solution_on (fun t => `|t| <= inject_Q (tmax rho qM)) (poly_field p) (fun t => y0 + Y t).
Proof.
  apply (snd (poly_solution_on p _ _)). intros i Hi.
  pose proof (germ_ode_solution_on Fh rho qM rho_pos qM_pos Fh_l1 Y HY i ltac:(lia)
    (fun t => (tuple_nth i fs 0).[Y t]) (fun t Hx _ => symmetry (F_germ_eval i _ (Y t) Hx))) as D.
  apply (is_derivative_on_vadd_const _ (y0\_i)) in D.
  refine (is_derivative_on_ext _ _ _ _ _ _ _ D).
  - intros t _. rewrite vec_plus_spec, alg_add by lia. apply vadd_proper; [reflexivity|].
    apply (tuple_nth_ext2 (Y t) (Y t) vzero 0 (reflexivity _) i). lia.
  - intros t _. apply fs_eval. lia.
Defined.
End Ball.

(* real time: sol agrees with the germ solution on [-T, T] *)
Lemma sol_ball t : `|t| <= inject_Q (tmax rho qM) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (sol t) vzero == germ_eval (ygerm Fh rho qM rho_pos qM_pos Fh_l1 j Hj) (time_point t) Hx.
Proof. exact (Ypt_ball Fh rho qM rho_pos qM_pos Fh_l1 t). Qed.

(* the Taylor series of component j converges to the solution on [-T, T] *)
Lemma sol_series j t : (j < S d)%nat -> in_interval (- Tm) Tm t ->
  vconverges_to (vsum (tterm (K_act := scalar_module) (gcoeff j) t)) (tuple_nth j (sol t) vzero).
Proof. intros Hj [T0 T1]. apply (step_series (Time := R) sol sol_ball j t Hj). apply abs_between; assumption. Qed.

Lemma sol_converges_nth j t : (j < S d)%nat -> in_interval (- rad) rad t ->
  vconverges_to (vsum (tterm (K_act := scalar_module) (gcoeff j) t)) (tuple_nth j (sol t) vzero).
Proof. intros Hj It. apply sol_series, rad_interval, It; exact Hj. Qed.

Lemma gcoeff_zero j : (j < S d)%nat -> gcoeff j 0 == 0.
Proof. intros Hj. unfold gcoeff. simpl Nat.iter. rewrite poly_comp1_eval, vec0_nth. reflexivity. Qed.

Lemma sol_zero : sol 0 == 0.
Proof.
  apply (tuple_nth_ext' _ _ vzero 0). intros j Hj. rewrite vec0_nth. transitivity (vzero : E); [|symmetry; apply alg_zero].
  assert (I0 : in_interval (- rad) rad 0) by (apply abs_interval; rewrite (proj2 (abs_zero 0)) by reflexivity; apply rad_nonneg).
  apply (vconverges_unique (vsum (tterm (K_act := scalar_module) (gcoeff j) 0))); [apply sol_converges_nth; auto|].
  intros eps He. exists 0%nat. intros N _.
  assert (Z : vsum (tterm (K_act := scalar_module) (gcoeff j) 0) N == vzero).
  { rewrite <- (vsum_vzero N). apply vsum_ext. intros [|m] _; rewrite tterm_gcoeff; cbn [npow].
    - rewrite vscale1. unfold coeff. rewrite gcoeff_zero, alg_zero by exact Hj. apply vscale_vzero.
    - setoid_replace (0 * npow (0 : R) m) with (0 : R) by ring. apply vscale_zero. }
  rewrite Z, vsub_diag, norm_vzero. apply inject_Q_nonneg, Qlt_le_weak, He.
Qed.

(* the step solution solves the IVP on [-rad, rad]: y_i' = p_i(y) for every component *)
Theorem solution_components i (Hi : (i < S d)%nat) :
  is_derivative (fun t => (Ysol t) \_ i) (fun t => (tuple_nth i p 0).[Ysol t]) (- rad) rad.
Proof.
  pose proof (fst (poly_solution_on p _ _) (step_solution_on (Time := R) sol sol_ball) i ltac:(lia)) as D.
  refine (is_derivative_on_mono _ _ _ _ _ D). intros t It.
  apply (le_trans _ rad); [|exact rad_tmax]. destruct It as [T0 T1]. apply abs_between; assumption.
Defined.
(* the components give the IVP on E^(S d) *)
Theorem solution_is_ode : ode_solution (poly_field p) (- rad) rad Ysol.
Proof.
  apply (snd (poly_solution p _ _ _)). intros i Hi.
  refine (is_derivative_ext _ _ _ _ _ _ _ _ (solution_components i ltac:(lia))); intros t; reflexivity.
Defined.
(* in real time the Taylor terms are c_n t^n *)
Lemma vsum_ps_sum j t N : vsum (tterm (K_act := scalar_module) (gcoeff j) t) N == vps_sum (NormedModule0 := scalar_module) (coeff j) t N.
Proof.
  unfold vps_sum. apply vsum_ext. intros n _. unfold tterm, coeff. symmetry. apply act_pow_vscale.
Qed.

End Solver.

(* the value does not depend on the radius of the weighted norm *)
Lemma sol_weight `{CR : ConstructiveReals} {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}
  d p y0 rho1 rho2 `{!QPos rho1} `{!QPos rho2} t :
  abs t <= rad d p y0 rho1 -> abs t <= rad d p y0 rho2 -> sol d p y0 rho1 t == sol d p y0 rho2 t.
Proof.
  intros H1 H2. apply (tuple_nth_ext' _ _ vzero vzero). intros j Hj.
  apply (vconverges_unique (vsum (tterm (K_act := scalar_module) (gcoeff d p y0 j) t)));
    apply sol_converges_nth; auto; apply abs_interval; assumption.
Qed.

(* the weighted norm is the solver's computed norm poly_M_with, with the norm of E *)
Section NormBridge.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Local Open Scope algebra_scope.

Lemma mpoly_norm_with e w (q : @mpoly E e) : mpoly_norm e w q == poly_norm_with norm w q.
Proof.
  revert q; induction e as [|e IH]; intros q; [reflexivity|].
  induction q as [|c q IHq]; [reflexivity|].
  change (mpoly_norm e w c + w * mpoly_norm (S e) w q == poly_norm_with norm w c + w * poly_norm_with (d := S e) norm w q).
  rewrite IH, IHq. reflexivity.
Qed.

Lemma mpoly_vec_norm_with {d e} w (q : (@mpoly E (S d))^e) : mpoly_vec_norm w q == poly_vec_bound_with norm w q.
Proof.
  induction e as [|e IH]; [reflexivity|].
  destruct (destruct_tuple_cons q) as [q0 [qs ->]].
  rewrite mpoly_vec_norm_cons, poly_vec_bound_with_cons, mpoly_norm_with, IH. reflexivity.
Qed.

Lemma Mw_poly_M_with d (p : (@mpoly E (S d))^(S d)) y0 rho `{!QPos rho} :
  Mw d p y0 rho == poly_M_with norm (inject_Q rho) p y0.
Proof. unfold Mw, poly_M_with. rewrite mpoly_vec_norm_with. reflexivity. Qed.

End NormBridge.

(* over the reals the norm is abs: the solver's poly_M *)
Section RealNormBridge.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

Lemma Mw_poly_M d (p : (@mpoly R (S d))^(S d)) y0 rho `{!QPos rho} : Mw d p y0 rho == poly_M (inject_Q rho) p y0.
Proof. pose proof (Mw_poly_M_with d p y0 rho) as X. exact X. Qed.
End RealNormBridge.

(* The step of the solver from derivative polynomials computed once in advance.
   The Taylor sum of order N from the derivative polynomials P_n = L_p^n(x_i) of p, evaluated
   at y, is y_i plus the partial sum of the solution germ of p shifted to y.
   Over a complete normed algebra E with time in a normed algebra K acting on E, the Taylor
   polynomial evaluated by Horner's scheme with the action (taylor_value_with): taylor_error_on,
   its distance to the step value, and taylor_increment_on, its distance to y_i.  The solver's
   taylor_value is the instance K = E = R. *)
Import ListNotations.
Open Scope algebra_scope.

(* shifting a polynomial system x |-> x + y0 commutes with Lie derivatives *)
Section Shift.
Context `{A_semiRing : SemiRing}.
Add Ring SRing: (ComSemiRingTheory (A := A)).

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
End Shift.

Section TaylorError.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (y : E^(S d)) (i : nat) (rho : Q).
Context `{rho_pos : !QPos rho}.
Hypothesis Hi : (i < S d)%nat.

(* the Hurwitz coefficients P_n(y) of the Taylor sum *)
Definition taylor_hcoeffs n : E := (Nat.iter n (lie_deriv p) (poly_comp1 i)).[y].

(* the coefficients: P_0(y) = y_i and P_(k+1)(y) is the coefficient of the shifted solution *)
Lemma taylor_hcoeffs_zero : taylor_hcoeffs 0 == y\_i.
Proof. unfold taylor_hcoeffs. cbn [Nat.iter]. apply poly_comp1_eval. Qed.

Lemma taylor_hcoeffs_shift k : taylor_hcoeffs (S k) == gcoeff d p y i (S k).
Proof.
  unfold gcoeff, fs, shift_mpoly. destruct (seq_to_tuple _ _) as [tau Htau].
  assert (Htau' : forall j, (j < S d)%nat -> tau\_j == poly_comp1 j + const_to_mpoly (S d) y\_j)
    by (intros; rewrite Htau; auto; reflexivity).
  assert (Ey : eval_tuple_rec tau 0 == y).
  { apply (tuple_nth_ext' _ _ 0 0); intros j Hj.
    rewrite eval_tuple_rec_nth, Htau' by auto.
    rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval, vec0_nth. ring. }
  unfold taylor_hcoeffs. rewrite (iter_shift y tau Htau' p i k Hi), mpoly_composition_spec, Ey. reflexivity.
Qed.

(* Time in a normed algebra K acting on E *)
Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Local Abbreviation tsum t N := (vsum (tterm taylor_hcoeffs t) N).
Local Abbreviation ssum t N := (vsum (tterm (gcoeff d p y i) t) N).

(* the Taylor sum is y_i plus the partial sum of the shifted solution *)
Lemma taylor_shift (t : Time) n : tsum t (S n) == vadd (y\_i) (ssum t (S n)).
Proof.
  rewrite !vsum_S_fun. unfold tterm at 1 3. cbn [act_pow]. change (![0]) with (1 : R). rewrite !vscale1.
  rewrite taylor_hcoeffs_zero, (gcoeff_zero d p y i Hi), (alg_zero (E := E)), vadd0_l.
  apply vadd_proper; [reflexivity|]. apply vsum_ext. intros k _. unfold tterm.
  apply vscale_proper; [reflexivity|]. apply act_pow_setoid, taylor_hcoeffs_shift.
Qed.

(* the Taylor polynomial of order n with coefficients sc k (P_k(y)), sc k c = c / k!, evaluated
   at t by Horner's scheme with the action of t, is the Taylor sum *)
Lemma eval_poly_act_vsum (q : @poly E) (x : Time) :
  eval_poly_act act q x == vsum (fun n => act_pow x n (nth n q 0)) (length q).
Proof.
  induction q as [|h q IH]; cbn [eval_poly_act length].
  - apply alg_zero.
  - rewrite vsum_S_fun, alg_add, IH, act_vsum_r. reflexivity.
Qed.

Lemma taylor_value_with_terms (sc : nat -> E -> E) (Hsc : forall k c, sc k c == vscale ![k] c) (t : Time) n :
  taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) n) y t == tsum t (S n).
Proof.
  unfold taylor_value_with. rewrite eval_poly_act_vsum, taylor_coeffs_with_length, taylor_list_length.
  apply vsum_ext. intros k Hk. unfold tterm.
  rewrite taylor_coeffs_with_nth by (rewrite taylor_list_length; exact Hk).
  rewrite Hsc, act_pow_vscale. apply vscale_proper; [reflexivity|]. apply act_pow_proper.
  rewrite rev_nth by (rewrite taylor_list_length; exact Hk). rewrite taylor_list_length.
  replace (S n - S k)%nat with (n - k)%nat by lia.
  rewrite taylor_list_nth, poly_lie_deriv_eq by lia. reflexivity.
Qed.

Variable Y : Time -> E^(S d).
Hypothesis HY : forall t, `|t| <= inject_Q (tmax rho (qM d p y rho)) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm _ rho _ rho_pos (qM_pos d p y rho) (Fh_l1 d p y rho) j Hj) (time_point t) Hx.

(* the step value and the Taylor sum of order N differ by at most 2 rho q^(N+1)
   for q >= |t| Rb, 2 q <= 1 *)
Lemma taylor_error_on (sc : nat -> E -> E) (Hsc : forall k c, sc k c == vscale ![k] c) t (Ht : `|t| <= inject_Q (tmax rho (qM d p y rho))) N q :
  `|t| * Rb d p y rho <= q -> (1 + 1) * q <= 1 ->
  `|vsub (vadd (y\_i) (tuple_nth i (Y t) vzero)) (taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t)|
    <= (1 + 1) * inject_Q rho * npow q (S N).
Proof.
  intros Hq Hq2. rewrite (taylor_value_with_terms sc Hsc), taylor_shift, vsub_vadd, vsub_diag, vadd0_l.
  apply (step_tail d p y rho Y HY); auto.
  - apply (le_trans _ (`|t| * Rb d p y rho)); [apply mul_pos_pos; [apply norm_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y rho) (Rc_le_Rb d p y rho))]|exact Hq].
  - apply (le_trans _ (`|t| * Rb d p y rho)); [|exact Hq]. apply mul_le_compat_pos; [apply norm_nonneg|apply Rc_le_Rb].
Qed.
(* the Taylor sum differs from y_i by at most 2 rho |t| Rb for 2 |t| Rb <= 1 *)
Lemma taylor_increment_on (sc : nat -> E -> E) (Hsc : forall k c, sc k c == vscale ![k] c) (t : Time) N : (1 + 1) * (`|t| * Rb d p y rho) <= 1 ->
  `|vsub (taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t) (y\_i)|
    <= (1 + 1) * inject_Q rho * (`|t| * Rb d p y rho).
Proof.
  intros Hq. rewrite (taylor_value_with_terms sc Hsc), taylor_shift, vsub_vadd_l.
  set (q := `|t| * Rb d p y rho) in *. set (K := (inject_Q rho : R)).
  assert (q0 : 0 <= q) by (apply mul_pos_pos; [apply norm_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y rho) (Rc_le_Rb d p y rho))]).
  assert (K0 : 0 <= K) by apply (rho_nonneg rho).
  assert (Tm : forall m, `|tterm (gcoeff d p y i) t m| <= K * npow q m).
  { intros m. apply (le_trans _ _ _ (tterm_norm _ _ _)).
    apply (le_trans _ (npow (`|t|) m * (K * npow (Rc d p y rho) m))).
    { setoid_replace (npow (`|t|) m * ![m] * `|gcoeff d p y i m|) with (npow (`|t|) m * (![m] * `|gcoeff d p y i m|)) by ring.
      apply mul_le_compat_pos; [apply npow_pos, norm_nonneg|].
      pose proof (coeff_bound d p y rho i m Hi) as B. unfold coeff in B. rewrite norm_scale, (abs_pos (![m])) in B by apply invfact_pos.
      exact B. }
    setoid_replace (npow (`|t|) m * (K * npow (Rc d p y rho) m)) with (K * npow (`|t| * Rc d p y rho) m) by (rewrite npow_mult; ring).
    apply mul_le_compat_pos; [exact K0|].
    apply npow_monotone; [apply mul_pos_pos; [apply norm_nonneg|apply Rc_nonneg]|].
    apply mul_le_compat_pos; [apply norm_nonneg|apply Rc_le_Rb]. }
  assert (T0 : tterm (gcoeff d p y i) t 0 == vzero).
  { unfold tterm. cbn [act_pow]. rewrite (gcoeff_zero d p y i Hi), (alg_zero (E := E)). apply vscale_vzero. }
  (* |sum_(1 <= m <= n) c_m t^m| <= 2 K q - 2 K q^(n+1), since the term m = 0 vanishes *)
  assert (C : forall n, `|ssum t (S n)| <= (1 + 1) * K * q - (1 + 1) * K * npow q (S n)).
  { intros n. assert (S1 : ssum t 1 == vzero) by (rewrite vsum_S_fun, T0; cbn [vsum vsum_list seq]; apply vadd0).
    rewrite <- (vsub_vzero (ssum t (S n))), <- S1.
    pose proof (geometric_partial_diff _ K q 1 (S n) q0 Hq Tm ltac:(lia)) as G.
    cbn [npow] in G. rewrite mul1 in G. exact G. }
  apply (le_trans _ _ _ (C N)). apply le_iff_le0.
  setoid_replace ((1 + 1) * K * q - ((1 + 1) * K * q - (1 + 1) * K * npow q (S N))) with ((1 + 1) * K * npow q (S N)) by ring.
  apply mul_pos_pos; [apply mul_pos_pos; [|exact K0]|apply npow_pos, q0].
  rewrite <- Q1, <- archimedean.Qplus. apply inject_Q_nonneg. discriminate.
Qed.
End Ball.

End TaylorError.

Section TaylorValue.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingV: (ComRingTheory (A := A)).

Variables (d : nat) (p : (@mpoly A (S d))^(S d)) (y : A^(S d)) (i : nat) (rho : Q).
Context `{rho_pos : !QPos rho}.
Hypothesis Hi : (i < S d)%nat.

Lemma inv_fact_scale k (c : A) : inv_fact k * c == vscale ![k] c.
Proof. rewrite inv_fact_inv_factorial. reflexivity. Qed.

Lemma taylor_value_increment t N : (1 + 1) * (abs t * Rb d p y rho) <= 1 ->
  abs (taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t - y\_i) <= (1 + 1) * inject_Q rho * (abs t * Rb d p y rho).
Proof. exact (taylor_increment_on d p y i rho Hi (Time := A) _ inv_fact_scale t N). Qed.
End TaylorValue.
