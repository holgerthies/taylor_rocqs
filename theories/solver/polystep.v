(*
   One step of the solver for a polynomial problem y' = p(y), y(0) = y0

   The step solution is the solution of germode.v for the right-hand side p(x + y0),
   with the weight rho > 0 of the norm as a parameter.

   Definitions:
     shifted_rhs == the shifted right-hand side x |-> p(x + y0)
     rhs_bound == M, the maximum of rho and the weighted l1 norm of shifted_rhs
     rate_bound, max_step == the rate 4 M / rho and the largest step rho / (16 M)
     sol_coeff j n == the n-th Taylor coefficient of component j of the solution
     sol, local_solution t == the solution without the initial value, and y0 + sol

   Main results:
     rhs_bound_poly_M : over the reals M is the bound poly_M computed by the solver
     local_solution_correct : the local solution solves y' = p(y) for |t| <= tmax, for time
         in a normed algebra
     local_solution_correct_real : and for real time on [-max_step, max_step]
     taylor_error : the Taylor polynomial of order N is within 2 rho q^(N+1) of the
         solution at t, for q >= |t| rate_bound and q <= 1/2
     taylor_increment : and within 2 rho |t| rate_bound of y0
*)
From Stdlib Require Import Qpower Qround Arith Psatz List Ring ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz formalsolution hurwitzcomp.
Require Import polynomial polyivp normedspace derivative powerseries odesolution germ polygerm germcomp.
Require Import germode.

(** * Shifting the initial value to 0 *)
Import ListNotations.
Open Scope algebra_scope.

Section Shift.
Context `{A_semiRing : SemiRing}.
Add Ring SRing: (ComSemiRingTheory (A := A)).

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

(** * The step solution *)
Section Solver.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).
Local Open Scope algebra_scope.

Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (y0 : E^(S d)).
Variable rho : Q.
Context `{rho_pos : !QPos rho}.

Definition shifted_rhs := shift_mpoly p y0.
Definition rhs_bound := max (inject_Q rho) (mpoly_vec_norm (inject_Q rho) shifted_rhs).
Definition rate_bound := inject_Q 4 * rhs_bound * inject_Q (/ rho).
(* rho / (16 M), the largest step for the weight rho *)
Definition max_step := inv_approx (inject_Q 4 * rate_bound).

Lemma rho_nonneg : 0 <= (inject_Q rho : R).
Proof. apply inject_Q_nonneg, Qlt_le_weak, rho_pos. Qed.

Lemma rho_inv : inject_Q rho * inject_Q (/ rho) == (1 : R).
Proof. rewrite mulC. apply injectQ_inv. apply Qnot_eq_sym, Qlt_not_eq, rho_pos. Qed.

Lemma rho_le_rhs_bound : inject_Q rho <= rhs_bound.
Proof. apply max_le_left. Qed.

Lemma rate_bound_ge : inject_Q 4 <= rate_bound.
Proof.
  unfold rate_bound. rewrite <- (mul1 (inject_Q 4)) at 1. rewrite mulA. apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|].
  rewrite <- rho_inv. rewrite !(mulC _ (inject_Q (/ rho))).
  apply mul_le_compat_pos; [apply inject_Q_nonneg, Qinv_le_0_compat, Qlt_le_weak, rho_pos|apply rho_le_rhs_bound].
Qed.

Lemma four_rate_bound_ge1 : 1 <= inject_Q 4 * rate_bound.
Proof.
  apply (le_trans _ (inject_Q 4 * inject_Q 4)).
  - rewrite <- archimedean.Qmult, <- Q1. apply Qle. discriminate.
  - apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply rate_bound_ge].
Qed.

Lemma max_step_spec : inject_Q 4 * rate_bound * max_step == 1.
Proof. apply inv_approx_spec, four_rate_bound_ge1. Qed.

Lemma max_step_nonneg : 0 <= max_step.
Proof. apply inv_approx_pos, four_rate_bound_ge1. Qed.

Definition sol_deriv j n : E := (Nat.iter n (lie_deriv shifted_rhs) (poly_comp1 j)).[0].
Definition sol_coeff j n : E := ((![n]) *: sol_deriv j n)%V.

Lemma rho_part_pos : (0 < Qmake 5 27 * rho)%Q.
Proof. apply Qmult_lt_0_compat; [reflexivity|apply rho_pos]. Qed.

(* the comparison is built from the axioms of the reals only, so that this rational computes *)
Definition rhs_boundQ : Q :=
  projT1 (CR_Q_dense CR _ _ (CRplus_lt_compat_l CR rhs_bound _ _ (CR_of_Q_lt CR _ _ rho_part_pos))).
Definition coeff_rateQ : Q := (Qmake 27 8 * rhs_boundQ / rho)%Q.
Definition coeff_rate := inject_Q coeff_rateQ.

Lemma rhs_boundQ_spec : rhs_bound <= inject_Q rhs_boundQ /\ inject_Q rhs_boundQ <= inject_Q (Qmake 32 27) * rhs_bound.
Proof.
  unfold rhs_boundQ. destruct (CR_Q_dense CR _ _ _) as [q [H1 H2]]. cbn [projT1]. split.
  - rewrite <- (add0 rhs_bound), <- Q0. apply CRlt_asym. exact H1.
  - apply (le_trans _ (rhs_bound + inject_Q (Qmake 5 27 * rho))); [apply CRlt_asym; exact H2|].
    assert (Ec : inject_Q (Qmake 32 27) == (1 + inject_Q (Qmake 5 27) : R)).
    { rewrite <- Q1, <- archimedean.Qplus. apply injectQ_proper. reflexivity. }
    rewrite Ec, archimedean.Qmult. setoid_replace ((1 + inject_Q (Qmake 5 27)) * rhs_bound) with (rhs_bound + inject_Q (Qmake 5 27) * rhs_bound) by ring.
    apply le_le_plus_le; [apply le_refl|]. apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply rho_le_rhs_bound].
Qed.

Lemma rho_le_rhs_boundQ : (rho <= rhs_boundQ)%Q.
Proof. apply (Qle_of (R := CR)). apply (le_trans _ _ _ rho_le_rhs_bound), rhs_boundQ_spec. Qed.

Lemma rhs_boundQ_pos : (0 < rhs_boundQ)%Q.
Proof. apply (Qlt_le_trans _ rho); [apply rho_pos|apply rho_le_rhs_boundQ]. Qed.

Lemma coeff_rateQ_pos : (0 < coeff_rateQ)%Q.
Proof.
  unfold coeff_rateQ. apply Qlt_shift_div_l; [apply rho_pos|]. rewrite Qmult_0_l.
  apply Qmult_lt_0_compat; [reflexivity|apply rhs_boundQ_pos].
Qed.

Lemma coeff_rate_nonneg : 0 <= coeff_rate.
Proof. apply inject_Q_nonneg, Qlt_le_weak, coeff_rateQ_pos. Qed.

Lemma sol_coeff_bound j n : (j < S d)%nat -> `|sol_coeff j n| <= inject_Q rho * npow coeff_rate n.
Proof.
  intros Hj. apply (poly_coeff_rate _ _ _ (inject_Q rho)); [exact Hj|apply rho_pos|apply rho_nonneg|intros m; apply npow_inject_Qpower|apply Qlt_le_weak, rhs_boundQ_pos|].
  apply (le_trans _ rhs_bound); [apply max_le_right|apply rhs_boundQ_spec].
Qed.

Lemma coeff_rate_le : coeff_rate <= rate_bound.
Proof.
  unfold coeff_rate, coeff_rateQ, rate_bound. unfold Qdiv. rewrite !archimedean.Qmult.
  rewrite !(mulC _ (inject_Q (/ rho))).
  apply mul_le_compat_pos; [apply inject_Q_nonneg, Qinv_le_0_compat, Qlt_le_weak, rho_pos|].
  apply (le_trans _ (inject_Q (Qmake 27 8) * (inject_Q (Qmake 32 27) * rhs_bound))).
  { apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply rhs_boundQ_spec]. }
  assert (F : inject_Q (Qmake 27 8) * inject_Q (Qmake 32 27) == (inject_Q 4 : R))
    by (rewrite <- archimedean.Qmult; apply injectQ_proper; reflexivity).
  rewrite <- mulA, F. apply le_refl.
Qed.

Definition sol_radius : Q := (/ (2 * coeff_rateQ))%Q.

Lemma sol_radius_pos : (0 < sol_radius)%Q.
Proof. apply Qinv_lt_0_compat. apply Qmult_lt_0_compat; [reflexivity|apply coeff_rateQ_pos]. Qed.

Lemma sol_radius_rate : Qeq (sol_radius / 2 * (4 * coeff_rateQ))%Q 1%Q.
Proof. unfold sol_radius. field. apply Qnot_eq_sym, Qlt_not_eq, coeff_rateQ_pos. Qed.

Local Abbreviation T := (derivatives (eval_at (0 : E^(S d))) (S d)).
Definition rhs_series : H[multi_index (S d), E]^(S d) := tuple_map T shifted_rhs.

Lemma rhs_series_l1 i : (i < S d)%nat -> l1_bounded (rhs_series\_i) rho rhs_boundQ.
Proof.
  intros Hi L HL. unfold rhs_series. rewrite (tuple_map_nth T shifted_rhs i 0 0 Hi).
  apply (le_trans _ _ _ (derivatives_l1 d (inject_Q rho) rho (shifted_rhs\_i) L rho_nonneg (npow_inject_Qpower rho) HL)).
  apply (le_trans _ _ _ (mpoly_vec_norm_nth _ shifted_rhs i Hi)).
  apply (le_trans _ rhs_bound); [apply max_le_right|apply rhs_boundQ_spec].
Qed.

(* the derivatives at 0 of the solution, computed with the polynomials p at y0 *)
Definition taylor_deriv i n : E := (Nat.iter n (lie_deriv p) (poly_comp1 i)).[y0].
Definition sol_series_coeffs i n : E := match n with O => 0 | S _ => taylor_deriv i n end.

Lemma taylor_deriv_shift i k : (i < S d)%nat -> taylor_deriv i (S k) == sol_deriv i (S k).
Proof.
  intros Hi.
  unfold sol_deriv, shifted_rhs, shift_mpoly. destruct (seq_to_tuple _ _) as [tau Htau].
  assert (Htau' : forall j, (j < S d)%nat -> tau\_j == poly_comp1 j + const_to_mpoly (S d) y0\_j)
    by (intros; rewrite Htau; auto; reflexivity).
  assert (Ey : eval_tuple_rec tau 0 == y0).
  { apply (tuple_nth_ext' _ _ 0 0); intros j Hj.
    rewrite eval_tuple_rec_nth, Htau' by auto.
    rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval, vec0_nth. ring. }
  unfold taylor_deriv. rewrite (iter_shift y0 tau Htau' p i k Hi), mpoly_composition_spec, Ey. reflexivity.
Qed.

Lemma taylor_map_sol_deriv j n : (j < S d)%nat ->
  taylor_map (lie_deriv rhs_series) hurwitz_const (hurwitz_var j) n == sol_deriv j n.
Proof.
  intros Hj. pose proof (eval_at_hom (K := E) (0 : E^(S d))) as Hev. unfold taylor_map, hurwitz_const.
  assert (Ei : Nat.iter n (lie_deriv rhs_series) (hurwitz_var j) == Nat.iter n (lie_deriv rhs_series) (T (poly_comp1 j)))
    by (apply (iter_proper (lie_deriv rhs_series) (D_derivation := lie_deriv_derivation rhs_series)); symmetry; apply derivatives_var, Hj).
  rewrite (Ei idx0). unfold rhs_series. rewrite <- (derivatives_iter (eval_at 0) (S d) shifted_rhs (poly_comp1 j) n idx0).
  rewrite (derivatives_idx0 (eval_at 0) (ev_hom := Hev) (S d)). reflexivity.
Qed.

Lemma sol_deriv_zero j : (j < S d)%nat -> sol_deriv j 0 == 0.
Proof. intros Hj. unfold sol_deriv. simpl Nat.iter. rewrite poly_comp1_eval, vec0_nth. reflexivity. Qed.

Lemma sol_series_coeffs_spec j n : (j < S d)%nat ->
  taylor_map (lie_deriv rhs_series) hurwitz_const (hurwitz_var j) n == sol_series_coeffs j n.
Proof.
  intros Hj. rewrite taylor_map_sol_deriv by exact Hj. destruct n as [|n]; [apply sol_deriv_zero, Hj|].
  symmetry. apply taylor_deriv_shift, Hj.
Qed.

Local Abbreviation Yg := (ygerm rhs_series rho rhs_boundQ rho_pos rhs_boundQ_pos rhs_series_l1).
Definition sol_component_germ j (Hj : (j < S d)%nat) : germ (J := nat) (E := E) :=
  {| germ_coeffs := sol_series_coeffs j; germ_radius := germ_radius (Yg j Hj); germ_bound := germ_bound (Yg j Hj);
     germ_radius_pos := germ_radius_pos (Yg j Hj);
     germ_l1 := l1_bounded_ext _ _ _ _ (fun n => sol_series_coeffs_spec j n Hj) (germ_l1 (Yg j Hj)) |}.

Definition sol_component j (t : R) : E :=
  match lt_dec j (S d) with
  | left Hj => germ_eval (sol_component_germ j Hj) (time_point (K := R) (sym_proj (inject_Q (tmax rho rhs_boundQ)) t))
                 (sym_proj_half_radius rhs_series rho rhs_boundQ rho_pos rhs_boundQ_pos rhs_series_l1 j Hj t)
  | right _ => 0%V
  end.

Definition sol (t : R) : E^(S d) := proj1_sig (seq_to_tuple (def := 0%V) (fun j => sol_component j t) (S d)).

Local Abbreviation Tm := (inject_Q (tmax rho rhs_boundQ) : R).

Lemma tmax_sol_radius : (tmax rho rhs_boundQ == sol_radius / 2)%Q.
Proof.
  assert (R0 : (0 < rho)%Q) by apply rho_pos. pose proof rhs_boundQ_pos as M0.
  assert (N1 : ~ (rho == 0)%Q) by (intro Ez; rewrite Ez in R0; discriminate).
  assert (N2 : ~ (rhs_boundQ == 0)%Q) by (intro Ez; rewrite Ez in M0; discriminate).
  unfold tmax, rad_t, sol_radius, coeff_rateQ. field. auto.
Qed.

Lemma max_step_le_half : max_step <= inject_Q (sol_radius / 2).
Proof.
  assert (Ef : inject_Q (sol_radius / 2) * (inject_Q 4 * coeff_rate) == 1).
  { unfold coeff_rate. rewrite <- !archimedean.Qmult, <- Q1. apply injectQ_proper. apply sol_radius_rate. }
  assert (H0 : 0 <= inject_Q (sol_radius / 2) : Prop) by (apply inject_Q_nonneg, Qle_shift_div_l; [reflexivity|rewrite Qmult_0_l; apply Qlt_le_weak, sol_radius_pos]).
  setoid_replace max_step with (max_step * (inject_Q (sol_radius / 2) * (inject_Q 4 * coeff_rate))) by (rewrite Ef; ring).
  apply (le_trans _ (max_step * (inject_Q (sol_radius / 2) * (inject_Q 4 * rate_bound)))).
  - apply mul_le_compat_pos; [apply max_step_nonneg|]. apply mul_le_compat_pos; [exact H0|].
    apply mul_le_compat_pos; [apply inject_Q_nonneg; discriminate|apply coeff_rate_le].
  - setoid_replace (max_step * (inject_Q (sol_radius / 2) * (inject_Q 4 * rate_bound))) with (inject_Q (sol_radius / 2) * (inject_Q 4 * rate_bound * max_step)) by ring.
    rewrite max_step_spec, mul1. apply le_refl.
Qed.

Lemma max_step_le_tmax : max_step <= Tm.
Proof. rewrite (iq_eq _ _ tmax_sol_radius). apply max_step_le_half. Qed.

Lemma max_step_interval t : in_interval (- max_step) max_step t -> in_interval (- Tm) Tm t.
Proof.
  intros [A B]. split; [|exact (le_trans _ _ _ B max_step_le_tmax)].
  apply (le_trans _ (- max_step)); [apply le_opp, max_step_le_tmax|exact A].
Qed.

Lemma sol_nth j t : (j < S d)%nat -> tuple_nth j (sol t) 0%V = sol_component j t.
Proof. intros Hj. unfold sol. destruct (seq_to_tuple _ _) as [u Hu]. apply Hu, Hj. Qed.

Lemma tterm_sol_deriv j t n : tterm (K_act := scalar_module) (sol_deriv j) t n == (npow t n *: sol_coeff j n)%V.
Proof. rewrite tterm_real. unfold sol_coeff. apply vscale_mul. Qed.

Lemma sol_proper t1 t2 : t1 == t2 -> sol t1 == sol t2.
Proof.
  intros Et. apply (tuple_nth_ext' _ _ vzero vzero). intros j Hj. rewrite !sol_nth by exact Hj.
  unfold sol_component. destruct (lt_dec j (S d)) as [Hj'|]; [|reflexivity].
  apply germ_eval_time_proper, sym_proj_proper, Et.
Qed.

Lemma F_germ_eval i Hi (x : E^(S d)) Hx :
  germ_eval (F_germ rhs_series rho rhs_boundQ rho_pos rhs_series_l1 i Hi) x Hx == (shifted_rhs\_i).[x].
Proof.
  apply (poly_germ_eval d). intros a. cbn [F_germ germ_coeffs]. unfold rhs_series.
  rewrite (tuple_map_nth T shifted_rhs i 0 0 Hi). reflexivity.
Qed.

Definition local_solution t : E^(S d) := y0 + sol t.

Lemma local_solution_nth t i : (i < S d)%nat -> (local_solution t) \_ i == y0 \_ i + (sol t) \_ i.
Proof. intros Hi. apply vec_plus_spec, Hi. Qed.

Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Variable Y : Time -> E^(S d).
Hypothesis HY : forall t, `|t| <= inject_Q (tmax rho rhs_boundQ) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm rhs_series rho rhs_boundQ rho_pos rhs_boundQ_pos rhs_series_l1 j Hj) (time_point t) Hx.

Lemma local_solution_series j t : (j < S d)%nat -> `|t| <= inject_Q (tmax rho rhs_boundQ) ->
  vconverges_to (vsum (tterm (sol_deriv j) t)) (tuple_nth j (Y t) 0%V).
Proof.
  intros Hj Ht eps He.
  pose proof (time_half_radius rhs_series rho rhs_boundQ rho_pos rhs_boundQ_pos rhs_series_l1 j Hj t Ht) as Hx.
  destruct (germ_partial_converges _ _ Hx eps He) as [N0 HN].
  exists N0. intros N HN'. specialize (HN N HN'). rewrite germ_partial_tterm, <- (HY t Ht j Hj Hx) in HN.
  rewrite (vsum_ext _ (tterm (sol_deriv j) t)) in HN; [exact HN|].
  intros n _. apply tterm_proper. intros m. apply taylor_map_sol_deriv, Hj.
Qed.

Lemma local_solution_tail t (th : R) N j : (j < S d)%nat -> `|t| <= inject_Q (tmax rho rhs_boundQ) -> 0 <= th -> (1 + 1) * th <= 1 ->
  `|t| * coeff_rate <= th -> `|tuple_nth j (Y t) 0 - vsum (tterm (sol_deriv j) t) N| <= (1 + 1) * inject_Q rho * npow th N.
Proof.
  intros Hj Ht T0 T1 Tt. apply (series_geometric_tail _ _ (inject_Q rho) th N T0 T1); [|apply local_solution_series; assumption].
  intros n. apply (le_trans _ _ _ (tterm_norm _ _ _)).
  apply (le_trans _ (npow (`|t|) n * (inject_Q rho * npow coeff_rate n))).
  { setoid_replace (npow (`|t|) n * ![n] * `|sol_deriv j n|) with (npow (`|t|) n * (![n] * `|sol_deriv j n|)) by ring.
    apply mul_le_compat_pos; [apply npow_pos, norm_nonneg|].
    pose proof (sol_coeff_bound j n Hj) as B. unfold sol_coeff in B. rewrite norm_scale, (abs_pos (![n])) in B by apply invfact_pos.
    exact B. }
  setoid_replace (npow (`|t|) n * (inject_Q rho * npow coeff_rate n)) with (inject_Q rho * npow (`|t| * coeff_rate) n) by (rewrite npow_mult; ring).
  apply mul_le_compat_pos; [apply rho_nonneg|].
  apply npow_monotone; [apply mul_pos_pos; [apply norm_nonneg|apply coeff_rate_nonneg]|exact Tt].
Qed.

Theorem local_solution_correct : ode_solution_on (fun t => `|t| <= inject_Q (tmax rho rhs_boundQ)) (poly_field p) (fun t => y0 + Y t).
Proof.
  apply (snd (ode_solution_on_components p _ _)). intros i Hi.
  pose proof (ode_local_solution rhs_series rho rhs_boundQ rho_pos rhs_boundQ_pos rhs_series_l1 Y HY i ltac:(lia)
    (fun t => (tuple_nth i shifted_rhs 0).[Y t]) (fun t Hx _ => symmetry (F_germ_eval i _ (Y t) Hx))) as D.
  apply (is_derivative_on_vadd_const _ (y0\_i)) in D.
  refine (is_derivative_on_ext _ _ _ _ _ _ _ D).
  - intros t _. rewrite vec_plus_spec, alg_add by lia. apply vadd_proper; [reflexivity|].
    apply (tuple_nth_ext2 (Y t) (Y t) vzero 0 (reflexivity _) i). lia.
  - intros t _. apply (shift_mpoly_eval p). lia.
Defined.
End Ball.

Lemma sol_germ t : `|t| <= inject_Q (tmax rho rhs_boundQ) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (sol t) 0%V == germ_eval (ygerm rhs_series rho rhs_boundQ rho_pos rhs_boundQ_pos rhs_series_l1 j Hj) (time_point t) Hx.
Proof.
  intros Ht j Hj Hx. rewrite sol_nth by exact Hj. unfold sol_component. destruct (lt_dec j (S d)) as [Hj'|C]; [|contradiction].
  apply germ_eval_ext; [intros n; symmetry; apply sol_series_coeffs_spec, Hj|].
  intros [|k] Hk; [|cbn in Hk; lia]. apply sym_proj_tmax, abs_interval, Ht.
Qed.

Lemma sol_series j t : (j < S d)%nat -> in_interval (- Tm) Tm t ->
  vconverges_to (vsum (tterm (K_act := scalar_module) (sol_deriv j) t)) (tuple_nth j (sol t) 0%V).
Proof. intros Hj [T0 T1]. apply (local_solution_series (Time := R) sol sol_germ j t Hj). apply abs_between; assumption. Qed.

Lemma sol_converges_nth j t : (j < S d)%nat -> in_interval (- max_step) max_step t ->
  vconverges_to (vsum (tterm (K_act := scalar_module) (sol_deriv j) t)) (tuple_nth j (sol t) 0%V).
Proof. intros Hj It. apply sol_series, max_step_interval, It; exact Hj. Qed.

Lemma sol_zero : sol 0 == 0.
Proof.
  apply (tuple_nth_ext' _ _ vzero 0). intros j Hj. rewrite vec0_nth. transitivity (vzero : E); [|symmetry; apply alg_zero].
  assert (I0 : in_interval (- max_step) max_step 0) by (apply abs_interval; rewrite (proj2 (abs_zero 0)) by reflexivity; apply max_step_nonneg).
  apply (vconverges_unique (vsum (tterm (K_act := scalar_module) (sol_deriv j) 0))); [apply sol_converges_nth; auto|].
  intros eps He. exists 0%nat. intros N _.
  assert (Z : vsum (tterm (K_act := scalar_module) (sol_deriv j) 0) N == vzero).
  { rewrite <- (vsum_vzero N). apply vsum_ext. intros [|m] _; rewrite tterm_sol_deriv; cbn [npow].
    - rewrite vscale1. unfold sol_coeff. rewrite sol_deriv_zero, alg_zero by exact Hj. apply vscale_vzero.
    - setoid_replace (0 * npow (0 : R) m) with (0 : R) by ring. apply vscale_zero. }
  rewrite Z, vsub_diag, norm_vzero. apply inject_Q_nonneg, Qlt_le_weak, He.
Qed.

Theorem local_solution_components i (Hi : (i < S d)%nat) :
  is_derivative (fun t => (local_solution t) \_ i) (fun t => (p\_i).[local_solution t]) (- max_step) max_step.
Proof.
  pose proof (fst (ode_solution_on_components p _ _) (local_solution_correct (Time := R) sol sol_germ) i ltac:(lia)) as D.
  refine (is_derivative_on_mono _ _ _ _ _ D). intros t It.
  apply (le_trans _ max_step); [|exact max_step_le_tmax]. destruct It as [T0 T1]. apply abs_between; assumption.
Defined.
Theorem local_solution_correct_real : ode_solution (poly_field p) (- max_step) max_step local_solution.
Proof.
  apply (snd (ode_solution_components p _ _ _)). intros i Hi.
  refine (is_derivative_ext _ _ _ _ _ _ _ _ (local_solution_components i ltac:(lia))); intros t _; reflexivity.
Defined.
End Solver.

Lemma sol_radius_indep `{CR : ConstructiveReals} {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}
  d p y0 rho1 rho2 `{!QPos rho1} `{!QPos rho2} t :
  abs t <= max_step d p y0 rho1 -> abs t <= max_step d p y0 rho2 -> sol d p y0 rho1 t == sol d p y0 rho2 t.
Proof.
  intros H1 H2. apply (tuple_nth_ext' _ _ vzero vzero). intros j Hj.
  apply (vconverges_unique (vsum (tterm (K_act := scalar_module) (sol_deriv d p y0 j) t)));
    apply sol_converges_nth; auto; apply abs_interval; assumption.
Qed.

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

Lemma rhs_bound_poly_M_with d (p : (@mpoly E (S d))^(S d)) y0 rho `{!QPos rho} :
  rhs_bound d p y0 rho == poly_M_with norm (inject_Q rho) p y0.
Proof. unfold rhs_bound, poly_M_with. rewrite mpoly_vec_norm_with. reflexivity. Qed.

End NormBridge.

Section RealNormBridge.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

Lemma rhs_bound_poly_M d (p : (@mpoly R (S d))^(S d)) y0 rho `{!QPos rho} : rhs_bound d p y0 rho == poly_M (inject_Q rho) p y0.
Proof. pose proof (rhs_bound_poly_M_with d p y0 rho) as X. exact X. Qed.
End RealNormBridge.

(** * The Taylor polynomial from derivative polynomials computed in advance *)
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

Lemma taylor_deriv_zero : (taylor_deriv d p y i) 0 == y\_i.
Proof. unfold taylor_deriv. cbn [Nat.iter]. apply poly_comp1_eval. Qed.

Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Local Abbreviation tsum t N := (vsum (tterm (taylor_deriv d p y i) t) N).
Local Abbreviation ssum t N := (vsum (tterm (sol_deriv d p y i) t) N).

Lemma taylor_shift (t : Time) n : (tsum t (S n) == y\_i + ssum t (S n))%V.
Proof.
  rewrite !vsum_S_fun. unfold tterm at 1 3. cbn [act_pow]. change (![0]) with (1 : R). rewrite !vscale1.
  rewrite taylor_deriv_zero, (sol_deriv_zero d p y i Hi), (alg_zero (E := E)), vadd0_l.
  apply vadd_proper; [reflexivity|]. apply vsum_ext. intros k _. unfold tterm.
  apply vscale_proper; [reflexivity|]. apply act_pow_setoid, taylor_deriv_shift, Hi.
Qed.

Lemma eval_poly_act_vsum (q : @poly E) (x : Time) :
  eval_poly_act act q x == vsum (fun n => act_pow x n (nth n q 0)) (length q).
Proof.
  induction q as [|h q IH]; cbn [eval_poly_act length].
  - apply alg_zero.
  - rewrite vsum_S_fun, alg_add, IH, act_vsum_r. reflexivity.
Qed.

Lemma taylor_value_with_terms (sc : nat -> E -> E) (Hsc : forall k c, (sc k c == ![k] *: c)%V) (t : Time) n :
  (taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) n) y t == tsum t (S n))%V.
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
Hypothesis HY : forall t, `|t| <= inject_Q (tmax rho (rhs_boundQ d p y rho)) -> forall j (Hj : (j < S d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm _ rho _ rho_pos (rhs_boundQ_pos d p y rho) (rhs_series_l1 d p y rho) j Hj) (time_point t) Hx.

Lemma taylor_error (sc : nat -> E -> E) (Hsc : forall k c, (sc k c == ![k] *: c)%V) t (Ht : `|t| <= inject_Q (tmax rho (rhs_boundQ d p y rho))) N q :
  `|t| * rate_bound d p y rho <= q -> (1 + 1) * q <= 1 ->
  `|y\_i + tuple_nth i (Y t) 0 - taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t|
    <= (1 + 1) * inject_Q rho * npow q (S N).
Proof.
  intros Hq Hq2. rewrite (taylor_value_with_terms sc Hsc), taylor_shift, vsub_vadd, vsub_diag, vadd0_l.
  apply (local_solution_tail d p y rho Y HY); auto.
  - apply (le_trans _ (`|t| * rate_bound d p y rho)); [apply mul_pos_pos; [apply norm_nonneg|apply (le_trans _ _ _ (coeff_rate_nonneg d p y rho) (coeff_rate_le d p y rho))]|exact Hq].
  - apply (le_trans _ (`|t| * rate_bound d p y rho)); [|exact Hq]. apply mul_le_compat_pos; [apply norm_nonneg|apply coeff_rate_le].
Qed.
Lemma taylor_increment (sc : nat -> E -> E) (Hsc : forall k c, (sc k c == ![k] *: c)%V) (t : Time) N : (1 + 1) * (`|t| * rate_bound d p y rho) <= 1 ->
  `|taylor_value_with act sc (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t - y\_i|
    <= (1 + 1) * inject_Q rho * (`|t| * rate_bound d p y rho).
Proof.
  intros Hq. rewrite (taylor_value_with_terms sc Hsc), taylor_shift, vsub_vadd_l.
  set (q := `|t| * rate_bound d p y rho) in *. set (K := (inject_Q rho : R)).
  assert (q0 : 0 <= q) by (apply mul_pos_pos; [apply norm_nonneg|apply (le_trans _ _ _ (coeff_rate_nonneg d p y rho) (coeff_rate_le d p y rho))]).
  assert (K0 : 0 <= K) by apply (rho_nonneg rho).
  assert (Tm : forall m, `|tterm (sol_deriv d p y i) t m| <= K * npow q m).
  { intros m. apply (le_trans _ _ _ (tterm_norm _ _ _)).
    apply (le_trans _ (npow (`|t|) m * (K * npow (coeff_rate d p y rho) m))).
    { setoid_replace (npow (`|t|) m * ![m] * `|sol_deriv d p y i m|) with (npow (`|t|) m * (![m] * `|sol_deriv d p y i m|)) by ring.
      apply mul_le_compat_pos; [apply npow_pos, norm_nonneg|].
      pose proof (sol_coeff_bound d p y rho i m Hi) as B. unfold sol_coeff in B. rewrite norm_scale, (abs_pos (![m])) in B by apply invfact_pos.
      exact B. }
    setoid_replace (npow (`|t|) m * (K * npow (coeff_rate d p y rho) m)) with (K * npow (`|t| * coeff_rate d p y rho) m) by (rewrite npow_mult; ring).
    apply mul_le_compat_pos; [exact K0|].
    apply npow_monotone; [apply mul_pos_pos; [apply norm_nonneg|apply coeff_rate_nonneg]|].
    apply mul_le_compat_pos; [apply norm_nonneg|apply coeff_rate_le]. }
  assert (T0 : tterm (sol_deriv d p y i) t 0 == vzero).
  { unfold tterm. cbn [act_pow]. rewrite (sol_deriv_zero d p y i Hi), (alg_zero (E := E)). apply vscale_vzero. }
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

Lemma inv_fact_scale k (c : A) : inv_fact k * c == (![k] *: c)%V.
Proof. rewrite inv_fact_inv_factorial. reflexivity. Qed.

Lemma taylor_value_increment t N : (1 + 1) * (abs t * rate_bound d p y rho) <= 1 ->
  abs (taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y t - y\_i) <= (1 + 1) * inject_Q rho * (abs t * rate_bound d p y rho).
Proof. exact (taylor_increment d p y i rho Hi (Time := A) _ inv_fact_scale t N). Qed.
End TaylorValue.
