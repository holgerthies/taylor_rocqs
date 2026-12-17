(* Correctness of the formal solution for IVPs  y' = F(y), y(0) = 0  whose right-hand side
   F consists of germs over a complete normed algebra E with radius rho and bound M:
   the components y_i = tau(x_i) of the formal solution are germs with radius
   r = rho / (8 M), and for |t| <= r / 2 they satisfy y_i'(t) = F_i(y(t)).  The main step
   is tau(g) = g o y (hurwitzcomp.v) together with evaluation of compositions (germcomp.v). *)
From Stdlib Require Import ZArith QArith Qminmax Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean combinatorics tuple multiindex indexset hurwitz.
Require Import normedspace normedalgebra germ germeval psderivative seriesproduct taylorseries.
Require Import liederiv formalsolution formalbound hurwitzivp hurwitzcomp germcomp.
Require Import qpower realpowers derivative odederivative.

Local Open Scope algebra_scope.

Section Correctness.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing3: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing3 : (ComSemiRingTheory (A := E)).
Context {d : nat}.
Local Abbreviation P := H[multi_index d, E].
Add Ring PRing3 : (ComSemiRingTheory (A := P)).

(* the right-hand side: ||F_i||_rho <= M *)
Variable F : P^d.
Variables (rho M : Q).
Hypothesis (Hrho : (0 < rho)%Q) (HM : (0 < M)%Q).
Hypothesis HF : forall i, (i < d)%nat -> l1_bounded (F\_i) rho M.

Local Abbreviation tau := (taylor_map (lie_deriv F) hurwitz_const).

#[local] Instance lie_derivation : Derivation (lie_deriv F) := lie_deriv_derivation F.

Lemma tau_hom : SemiRingHom tau.
Proof. exact (solution_hom _ _ _ (proj1 (power_series_ode_formal_solution F))). Qed.
#[local] Existing Instance tau_hom.

(* the solution components are germs with radius rad_t and bound bound_y = rho / 4,
   evaluated for |t| <= tmax = rad_t / 2 *)
Definition rad_t : Q := rho / (8 * M).
Definition bound_y : Q := rad_t * (2 * M).
Definition tmax : Q := rad_t / 2.

Lemma rad_t_pos : (0 < rad_t)%Q.
Proof. unfold rad_t. apply Qlt_shift_div_l; lra. Qed.

Lemma bound_y_eq : (bound_y == rho / 4)%Q.
Proof. unfold bound_y, rad_t. field. intro; lra. Qed.

Lemma quarter_half : (rho / 4 <= rho / 2)%Q.
Proof. unfold Qdiv. apply Qmult_le_l; [exact Hrho|unfold QArith_base.Qle; simpl; lia]. Qed.

Lemma bound_y_nonneg : (0 <= bound_y)%Q.
Proof. rewrite bound_y_eq. apply Qle_shift_div_l; lra. Qed.

Lemma tmax_nonneg : (0 <= tmax)%Q.
Proof. unfold tmax. pose proof rad_t_pos. apply Qle_shift_div_l; lra. Qed.

Lemma tmax_eq : (tmax == Qmake 1 2 * rad_t)%Q.
Proof. unfold tmax. field. Qed.

Lemma y_zero i : (i < d)%nat -> tau (hurwitz_var i) 0%nat == 0.
Proof. intros Hi. exact (proj2 (power_series_solution_component F i Hi)). Qed.

(* y_i(0) = 0 and y_i' = tau(F_i), a germ with radius rad_t and bound 2 M *)
Lemma y_l1 i : (i < d)%nat -> l1_bounded (tau (hurwitz_var i)) rad_t bound_y.
Proof.
  intros Hi. apply l1_bounded_integral; [apply Qlt_le_weak, rad_t_pos|apply y_zero, Hi|].
  apply (l1_bounded_ext (tau (F\_i))); [intros n; symmetry; exact (proj1 (power_series_solution_component F i Hi) n)|].
  exact (@time_germ_bound _ (multi_index d) (multi_index_IndexSet d) E _ _ _ _ _ _ F (F\_i) rho M M Hrho HM HF (HF i Hi)).
Qed.

Lemma Yhalf i (Hi : (i < d)%nat) t :
  in_half_radius (time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi))
    (real_point (sclamp (inject_Q tmax) t)).
Proof.
  apply in_half_radius_real. simpl germ_radius.
  apply (le_trans _ _ _ (sclamp_abs _ (inject_Q_nonneg' _ tmax_nonneg) t)). apply le_refl.
Qed.

(* the solution: y_i(t) for |t| <= T, extended constantly outside *)
Definition Yv (i : nat) (t : R) : E :=
  match lt_dec i d with
  | left Hi => germ_eval (time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi))
                 (real_point (sclamp (inject_Q tmax) t)) (Yhalf i Hi t)
  | right _ => vzero
  end.

Definition Ypt (t : R) : E^d := proj1_sig (seq_to_tuple (def := vzero) (fun i => Yv i t) d).

Lemma Ypt_nth i t : (i < d)%nat -> tuple_nth i (Ypt t) vzero = Yv i t.
Proof. intros Hi. unfold Ypt. destruct (seq_to_tuple _ d) as [y Hy]. apply Hy, Hi. Qed.

Local Abbreviation Tm := (inject_Q tmax : R).

Lemma sclamp_tmax t : in_interval (- Tm) Tm t -> sclamp Tm t == t.
Proof. intros It. apply sclamp_id, It. Qed.

Lemma abs_sclamp_tmax t : abs (sclamp Tm t) <= inject_Q (Qmake 1 2 * rad_t).
Proof. rewrite <- (iq_eq _ _ tmax_eq). apply (sclamp_abs _ (inject_Q_nonneg' _ tmax_nonneg) t). Qed.

Lemma y_geo_at i (Hi : (i < d)%nat) t :
  geo_series (tterm (tau (hurwitz_var i)) (sclamp Tm t)) (inject_Q bound_y) (Qmake 1 2)
    (germ_eval (time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi))
       (real_point (sclamp Tm t)) (Yhalf i Hi t)).
Proof. apply time_germ_geo; [discriminate|apply Qle_refl|apply abs_sclamp_tmax]. Qed.

(* the series of y_i at t converges geometrically to y_i(t) *)
Lemma y_geo i t : (i < d)%nat -> in_interval (- Tm) Tm t ->
  geo_series (tterm (tau (hurwitz_var i)) t) (inject_Q bound_y) (Qmake 1 2) (Yv i t).
Proof.
  intros Hi It. unfold Yv. destruct (lt_dec i d) as [Hi'|C]; [|contradiction].
  apply (geo_ext _ _ _ _ _ _ (fun n => tterm_proper_t _ _ _ n (sclamp_tmax t It)) (reflexivity _) (y_geo_at i Hi' t)).
Qed.

(* |y_i(t)| <= rho / 4 *)
Lemma Y_norm i t : `|Yv i t| <= inject_Q bound_y.
Proof.
  unfold Yv. destruct (lt_dec i d) as [Hi|C].
  - exact (geo_value_norm _ _ _ _ (y_zero i Hi) (y_geo_at i Hi t)).
  - rewrite norm_vzero. apply inject_Q_nonneg', bound_y_nonneg.
Qed.

(* y(t) lies in the domain of germs of radius >= rho *)
Lemma Ydom (g : germ (J := multi_index d) (E := E)) t : (rho <= germ_radius g)%Q -> in_half_radius (K := E) g (Ypt t).
Proof.
  intros Hg i Hi. cbn [idx_dim multi_index_IndexSet] in Hi. rewrite Ypt_nth by exact Hi.
  apply (le_trans _ _ _ (Y_norm i t)). apply archimedean.Qle. rewrite bound_y_eq.
  apply (Qle_trans _ (rho / 2)); [exact quarter_half|].
  unfold Qdiv. apply Qmult_le_compat_r; [exact Hg|discriminate].
Qed.

Lemma bound_y_half (g : germ (J := multi_index d) (E := E)) : (rho <= germ_radius g)%Q -> (bound_y <= germ_radius g / 2)%Q.
Proof.
  intros Hg. rewrite bound_y_eq. apply (Qle_trans _ (rho / 2)).
  - exact quarter_half.
  - unfold Qdiv. apply Qmult_le_compat_r; [exact Hg|discriminate].
Qed.

(* For a germ g of radius >= rho, the series of tau(g) = g o y at t converges to g(y(t)). *)
Theorem taylor_series_germ (g : germ (J := multi_index d) (E := E)) t (Hx : in_half_radius (K := E) g (Ypt t)) :
  (rho <= germ_radius g)%Q -> in_interval (- Tm) Tm t ->
  vconverges_to (vsum (tterm (tau (germ_coeffs g)) t)) (germ_eval g (Ypt t) Hx).
Proof.
  intros Hg It.
  assert (Ht : abs t <= inject_Q (Qmake 1 2 * rad_t)).
  { rewrite <- (iq_eq _ _ tmax_eq). destruct It as [T0 T1]. apply abs_between; assumption. }
  pose proof (comp_eval (d := d) (fun i => tau (hurwitz_var i)) rad_t bound_y (Qlt_le_weak _ _ rad_t_pos)
                bound_y_nonneg y_zero y_l1 t Ht (Ypt t)
                (fun j Hj => eq_rect_r (fun x => geo_series _ _ _ x) (y_geo j t Hj It) (Ypt_nth j t Hj))
                g Hx (bound_y_half g Hg)) as C.
  intros eps He. destruct (C eps He) as [N0 HN]. exists N0. intros N HNN.
  rewrite (vsum_ext _ (tterm (hcomp (fun i => tau (hurwitz_var i)) (germ_coeffs g)) t)); [apply HN, HNN|].
  intros n _. apply tterm_proper. apply taylor_map_comp.
Qed.

(* the germ F_i *)
Definition F_germ i (Hi : (i < d)%nat) : germ (J := multi_index d) (E := E) :=
  {| germ_coeffs := F\_i; germ_radius := rho; germ_bound := M; germ_radius_pos := Hrho; germ_l1 := HF i Hi |}.

(* The solution satisfies the ODE:  y_i'(t) = F_i(y(t))  for |t| <= T = rho / (16 M). *)
Theorem germ_ode_solution i (Hi : (i < d)%nat) :
  is_derivative (Yv i) (fun t => germ_eval (F_germ i Hi) (Ypt t) (Ydom (F_germ i Hi) t (Qle_refl rho))) (- Tm) Tm.
Proof.
  set (y := tau (hurwitz_var i)).
  pose proof (y_l1 i Hi) as Hy. fold y in Hy.
  pose proof rad_t_pos as Rt.
  assert (Rt' : ~ (rad_t == 0)%Q) by (intro; lra).
  apply (ps_derivative (fun n => vscale ![n] (y n)) (inject_Q bound_y) (inject_Q (/ rad_t)) Tm).
  - apply inject_Q_nonneg'. pose proof (Hy nil (NoDup_nil _)) as Z. simpl in Z. apply Qle_of. rewrite Q0. exact Z.
  - apply inject_Q_nonneg', Qinv_le_0_compat. lra.
  - apply inject_Q_nonneg', tmax_nonneg.
  - rewrite <- Q1, <- archimedean.Qplus, <- !archimedean.Qmult. apply archimedean.Qle.
    unfold tmax. assert (E1 : (rad_t / 2 * / rad_t == Qmake 1 2)%Q) by (field; exact Rt').
    rewrite E1. simpl. lra.
  - intros n. rewrite norm_scale, (abs_pos ![n]) by apply invfact_pos.
    pose proof (l1_bounded_coeff y rad_t bound_y n Hy) as C.
    unfold hurwitz_weight in C. rewrite nat_degree, nat_fact, Qpower_qpow in C.
    assert (W : inject_Q (qpow rad_t n / inject_Z (Z.of_nat (fact n)))%Q == (inject_Q (qpow rad_t n) * ![n] : R)).
    { rewrite invfact_Q, <- archimedean.Qmult. apply injectQ_proper.
      rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0. rewrite positive_nat_Z. reflexivity. }
    rewrite W in C. rewrite npow_inject_qpow.
    assert (I1 : inject_Q (qpow (/ rad_t) n) * inject_Q (qpow rad_t n) == (1 : R)).
    { rewrite <- archimedean.Qmult, <- qpow_mul, <- Q1. apply injectQ_proper.
      rewrite (qpow_eq _ 1) by (field; exact Rt'). clear. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. }
    setoid_replace (![n] * `|y n|) with (inject_Q (qpow (/ rad_t) n) * (`|y n| * (inject_Q (qpow rad_t n) * ![n])))
      by (setoid_replace (inject_Q (qpow (/ rad_t) n) * (`|y n| * (inject_Q (qpow rad_t n) * ![n])))
            with ((inject_Q (qpow (/ rad_t) n) * inject_Q (qpow rad_t n)) * (![n] * `|y n|)) by ring;
          rewrite I1; ring).
    rewrite (mulC (inject_Q bound_y)). apply mul_le_compat_pos; [apply inject_Q_nonneg', qpow_nonneg, Qinv_le_0_compat; lra|exact C].
  - intros x Ix. apply abs_between; apply Ix.
  - intros x Ix. intros eps He.
    destruct (geo_converges _ _ _ _ (y_geo i x Hi Ix) eps He) as [N0 HN]. exists N0. intros N HNN.
    unfold vps_sum. rewrite (vsum_ext _ (tterm y x)); [apply HN, HNN|].
    intros n _. unfold tterm. rewrite vscale_mul. reflexivity.
  - intros x Ix.
    pose proof (taylor_series_germ (F_germ i Hi) x (Ydom (F_germ i Hi) x (Qle_refl rho)) (Qle_refl rho) Ix) as C.
    intros eps He. destruct (C eps He) as [N0 HN]. exists N0. intros N HNN.
    unfold vps_sum. rewrite (vsum_ext _ (tterm (tau (F\_i)) x)); [apply HN, HNN|].
    intros n _. unfold tterm, vps_deriv.
    destruct (power_series_solution_component F i Hi) as [Cd _].
    pose proof (Cd n) as Cn. rewrite pdiff0_nat in Cn. fold y in Cn.
    rewrite <- vscale_mul, <- vscale_mul. rewrite <- Cn.
    apply vscale_proper; [|reflexivity].
    pose proof (ntimes_invfact n 1) as NI. rewrite ntimes_spec, !mul1 in NI.
    rewrite ntimes_spec, mul1. rewrite <- NI. ring.
Qed.
End Correctness.
