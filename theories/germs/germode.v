(* Correctness of the formal solution for IVPs  y' = F(y), y(0) = 0  whose right-hand side
   F consists of germs over a complete normed algebra E with radius rho and bound M:
   the components y_i = tau(x_i) of the formal solution are germs with radius
   r = 4 rho / (27 M), and for |t| <= r / 2 they satisfy y_i'(t) = F_i(y(t)).  The main step
   is tau(g) = g o y (hurwitzcomp.v) together with evaluation of compositions (germcomp.v). *)
From Stdlib Require Import ZArith QArith Qminmax Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import polyivp algebra archimedean combinatorics tuple multiindex indexset hurwitz.
Require Import normedspace normedalgebra germ germeval psderivative seriesproduct taylorseries.
Require Import liederiv formalsolution formalbound hurwitzivp hurwitzcomp germcomp.
Require Import qpower realpowers derivative seriesproduct intervalproj germops.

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

(* the solution components are germs with radius rad_t and bound bound_y = 8 rho / 27,
   evaluated for |t| <= tmax = rad_t / 2 *)
Definition rad_t : Q := 4 * rho / (27 * M).
Definition bound_y : Q := rad_t * (2 * M).
Definition tmax : Q := rad_t / 2.

Lemma rad_t_pos : (0 < rad_t)%Q.
Proof. unfold rad_t. apply Qlt_shift_div_l; lra. Qed.

Lemma bound_y_eq : (bound_y == 8 * rho / 27)%Q.
Proof. unfold bound_y, rad_t. field. intro; lra. Qed.

Lemma bound_half : (8 * rho / 27 <= rho / 2)%Q.
Proof.
  assert (E1 : (8 * rho / 27 == rho * (Qmake 8 27))%Q) by field. assert (E2 : (rho / 2 == rho * (Qmake 1 2))%Q) by field.
  rewrite E1, E2. apply Qmult_le_l; [exact Hrho|unfold QArith_base.Qle; simpl; lia].
Qed.

Lemma bound_y_nonneg : (0 <= bound_y)%Q.
Proof. rewrite bound_y_eq. apply Qle_shift_div_l; lra. Qed.

Lemma tmax_nonneg : (0 <= tmax)%Q.
Proof. unfold tmax. pose proof rad_t_pos. apply Qle_shift_div_l; lra. Qed.

Lemma tmax_eq : (tmax == Qmake 1 2 * rad_t)%Q.
Proof. unfold tmax. field. Qed.

Lemma y_zero i : (i < d)%nat -> tau (hurwitz_var i) 0%nat == 0.
Proof. intros Hi. exact (proj2 (power_series_solution_component F i Hi)). Qed.

(* y_i' = tau(F_i) is a germ with radius rad_t and bound 2 M *)
Lemma dy_l1 i : (i < d)%nat -> l1_bounded (tau (F\_i)) rad_t (2 * M).
Proof. intros Hi. exact (@time_germ_bound _ (multi_index d) (multi_index_IndexSet d) E _ _ _ _ _ _ F (F\_i) rho M M Hrho HM HF (HF i Hi)). Qed.

Lemma dy_coeff i n : (i < d)%nat -> tau (F\_i) n == tau (hurwitz_var i) (S n).
Proof. intros Hi. rewrite <- (proj1 (power_series_solution_component F i Hi) n), pdiff0_nat. reflexivity. Qed.

(* y_i(0) = 0, so y_i is a germ with radius rad_t and bound rad_t 2 M / 2 *)
Lemma y_l1 i : (i < d)%nat -> l1_bounded (tau (hurwitz_var i)) rad_t bound_y.
Proof.
  intros Hi. apply l1_bounded_integral; [apply Qlt_le_weak, rad_t_pos|apply y_zero, Hi|].
  apply (l1_bounded_ext (tau (F\_i))); [intros n; rewrite pdiff0_nat; apply dy_coeff, Hi|apply dy_l1, Hi].
Qed.

(* the solution component y_i as a germ in time *)
Definition ygerm i (Hi : (i < d)%nat) : germ (J := nat) (E := E) :=
  time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi).

(* the germ F_i *)
Definition F_germ i (Hi : (i < d)%nat) : germ (J := multi_index d) (E := E) :=
  {| germ_coeffs := F\_i; germ_radius := rho; germ_bound := M; germ_radius_pos := Hrho; germ_l1 := HF i Hi |}.

Lemma bound_y_half (g : germ (J := multi_index d) (E := E)) : (rho <= germ_radius g)%Q -> (bound_y <= germ_radius g / 2)%Q.
Proof.
  intros Hg. rewrite bound_y_eq. apply (Qle_trans _ (rho / 2)).
  - exact bound_half.
  - unfold Qdiv. apply Qmult_le_compat_r; [exact Hg|discriminate].
Qed.

(* Time in a normed algebra K acting on E: on the ball |t| <= T = rad_t / 2, any functions
   Y agreeing with the evaluated germs y_i satisfy Y_i'(t) = F_i(Y(t)). *)
Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Lemma ball_half j (Hj : (j < d)%nat) (t : Time) : `|t| <= inject_Q tmax -> in_half_radius (ygerm j Hj) (time_point t).
Proof. intros Ht. apply in_half_radius_time. exact Ht. Qed.

Variable Y : Time -> E^d.
Hypothesis HY : forall t, `|t| <= inject_Q tmax -> forall j (Hj : (j < d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm j Hj) (time_point t) Hx.

Lemma ball_geo j (Hj : (j < d)%nat) t : `|t| <= inject_Q tmax ->
  geo_series (tterm (tau (hurwitz_var j)) t) (inject_Q bound_y) (Qmake 1 2) (tuple_nth j (Y t) vzero).
Proof.
  intros Ht. pose proof (ball_half j Hj t Ht) as Hx.
  apply (geo_ext _ _ _ _ _ _ (fun n => reflexivity _) (symmetry (HY t Ht j Hj Hx))).
  apply time_germ_geo; [discriminate|apply Qle_refl|]. rewrite <- (iq_eq _ _ tmax_eq). exact Ht.
Qed.

Lemma ball_norm j (Hj : (j < d)%nat) t : `|t| <= inject_Q tmax -> `|tuple_nth j (Y t) vzero| <= inject_Q bound_y.
Proof. intros Ht. exact (geo_value_norm _ _ _ _ (y_zero j Hj) (ball_geo j Hj t Ht)). Qed.

Lemma ball_dom (g : germ (J := multi_index d) (E := E)) t : `|t| <= inject_Q tmax -> (rho <= germ_radius g)%Q ->
  in_half_radius (K := E) g (Y t).
Proof.
  intros Ht Hg j Hj. cbn [idx_dim multi_index_IndexSet] in Hj.
  apply (le_trans _ _ _ (ball_norm j Hj t Ht)). apply archimedean.Qle, bound_y_half, Hg.
Qed.

(* For a germ g of radius >= rho, the series of tau(g) = g o y at t converges to g(Y(t)). *)
Theorem ball_series_germ (g : germ (J := multi_index d) (E := E)) t (Hx : in_half_radius (K := E) g (Y t)) :
  (rho <= germ_radius g)%Q -> `|t| <= inject_Q tmax ->
  vconverges_to (vsum (tterm (tau (germ_coeffs g)) t)) (germ_eval g (Y t) Hx).
Proof.
  intros Hg Ht.
  assert (Ht' : `|t| <= inject_Q (Qmake 1 2 * rad_t)) by (rewrite <- (iq_eq _ _ tmax_eq); exact Ht).
  pose proof (comp_eval (d := d) (fun i => tau (hurwitz_var i)) rad_t bound_y (Qlt_le_weak _ _ rad_t_pos)
                bound_y_nonneg y_zero y_l1 t Ht' (Y t) (fun j Hj => ball_geo j Hj t Ht)
                g Hx (bound_y_half g Hg)) as C.
  intros eps He. destruct (C eps He) as [N0 HN]. exists N0. intros N HNN.
  rewrite (vsum_ext _ (tterm (hcomp (fun i => tau (hurwitz_var i)) (germ_coeffs g)) t)); [apply HN, HNN|].
  intros n _. apply tterm_proper. apply taylor_map_comp.
Qed.

(* the ODE on the ball: Y_i' = F_i(Y) for |t| <= T, for any G agreeing with F_i(Y) there *)
Theorem germ_ode_solution_on i (Hi : (i < d)%nat) (G : Time -> E) :
  (forall t Hx, `|t| <= inject_Q tmax -> G t == germ_eval (F_germ i Hi) (Y t) Hx) ->
  is_derivative_on (fun t => `|t| <= inject_Q tmax) (fun t => tuple_nth i (Y t) vzero) G.
Proof.
  intros HG.
  set (f' := time_germ (tau (F\_i)) rad_t (2 * M) rad_t_pos (dy_l1 i Hi)).
  apply (germ_eval_derivative_on (ygerm i Hi) f' (fun t => tuple_nth i (Y t) vzero) G (fun n => dy_coeff i n Hi) (Qle_refl rad_t)).
  - intros t Hx Ht. apply HY, Ht.
  - intros t Hx Ht. rewrite (HG t (ball_dom (F_germ i Hi) t Ht (Qle_refl rho)) Ht).
    apply (vconverges_unique (vsum (tterm (tau (F\_i)) t))).
    + exact (ball_series_germ (F_germ i Hi) t _ (Qle_refl rho) Ht).
    + intros eps He. destruct (germ_partial_converges f' _ Hx eps He) as [N0 HN].
      exists N0. intros N HNN. change (tau (F\_i)) with (germ_coeffs f'). rewrite <- (germ_partial_tterm f'). apply HN, HNN.
Qed.
End Ball.

Lemma Yhalf i (Hi : (i < d)%nat) t :
  in_half_radius (time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi))
    (time_point (K := R) (sym_proj (inject_Q tmax) t)).
Proof.
  apply (in_half_radius_time (K := R)). simpl germ_radius.
  apply (le_trans _ _ _ (sym_proj_abs _ (inject_Q_nonneg _ tmax_nonneg) t)). apply le_refl.
Qed.

(* the solution: y_i(t) for |t| <= T, extended constantly outside *)
Definition Yv (i : nat) (t : R) : E :=
  match lt_dec i d with
  | left Hi => germ_eval (time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi))
                 (time_point (K := R) (sym_proj (inject_Q tmax) t)) (Yhalf i Hi t)
  | right _ => vzero
  end.

Definition Ypt (t : R) : E^d := proj1_sig (seq_to_tuple (def := vzero) (fun i => Yv i t) d).

Lemma Ypt_nth i t : (i < d)%nat -> tuple_nth i (Ypt t) vzero = Yv i t.
Proof. intros Hi. unfold Ypt. destruct (seq_to_tuple _ d) as [y Hy]. apply Hy, Hi. Qed.

Local Abbreviation Tm := (inject_Q tmax : R).

Lemma sym_proj_tmax t : in_interval (- Tm) Tm t -> sym_proj Tm t == t.
Proof. intros It. apply sym_proj_id, It. Qed.

Lemma abs_sym_proj_tmax t : abs (sym_proj Tm t) <= inject_Q (Qmake 1 2 * rad_t).
Proof. rewrite <- (iq_eq _ _ tmax_eq). apply (sym_proj_abs _ (inject_Q_nonneg _ tmax_nonneg) t). Qed.

Lemma y_geo_at i (Hi : (i < d)%nat) t :
  geo_series (tterm (tau (hurwitz_var i)) (sym_proj Tm t)) (inject_Q bound_y) (Qmake 1 2)
    (germ_eval (time_germ (tau (hurwitz_var i)) rad_t bound_y rad_t_pos (y_l1 i Hi))
       (time_point (K := R) (sym_proj Tm t)) (Yhalf i Hi t)).
Proof. apply time_germ_geo; [discriminate|apply Qle_refl|apply abs_sym_proj_tmax]. Qed.

(* on [-T, T] the projected solution is the evaluated germ *)
Lemma Ypt_ball t : `|t| <= inject_Q tmax -> forall j (Hj : (j < d)%nat) Hx,
  tuple_nth j (Ypt t) vzero == germ_eval (ygerm j Hj) (time_point t) Hx.
Proof.
  intros Ht j Hj Hx. rewrite Ypt_nth by exact Hj. unfold Yv. destruct (lt_dec j d) as [Hj'|C]; [|contradiction].
  assert (Hj' = Hj) by apply Peano_dec.le_unique. subst Hj'.
  apply germ_eval_time_proper, sym_proj_tmax, abs_interval. exact Ht.
Qed.

Lemma abs_tmax t : in_interval (- Tm) Tm t -> `|t| <= inject_Q tmax.
Proof. intros [T0 T1]. apply abs_between; assumption. Qed.

(* the series of y_i at t converges geometrically to y_i(t) *)
Lemma y_geo i t : (i < d)%nat -> in_interval (- Tm) Tm t ->
  geo_series (tterm (tau (hurwitz_var i)) t) (inject_Q bound_y) (Qmake 1 2) (Yv i t).
Proof.
  intros Hi It. rewrite <- (Ypt_nth i t Hi). exact (ball_geo (Time := R) Ypt Ypt_ball i Hi t (abs_tmax t It)).
Qed.

(* |y_i(t)| <= 8 rho / 27 *)
Lemma Y_norm i t : `|Yv i t| <= inject_Q bound_y.
Proof.
  unfold Yv. destruct (lt_dec i d) as [Hi|C].
  - exact (geo_value_norm _ _ _ _ (y_zero i Hi) (y_geo_at i Hi t)).
  - rewrite norm_vzero. apply inject_Q_nonneg, bound_y_nonneg.
Qed.

(* y(t) lies in the domain of germs of radius >= rho *)
Lemma Ydom (g : germ (J := multi_index d) (E := E)) t : (rho <= germ_radius g)%Q -> in_half_radius (K := E) g (Ypt t).
Proof.
  intros Hg i Hi. cbn [idx_dim multi_index_IndexSet] in Hi. rewrite Ypt_nth by exact Hi.
  apply (le_trans _ _ _ (Y_norm i t)). apply archimedean.Qle. rewrite bound_y_eq.
  apply (Qle_trans _ (rho / 2)); [exact bound_half|].
  unfold Qdiv. apply Qmult_le_compat_r; [exact Hg|discriminate].
Qed.

(* For a germ g of radius >= rho, the series of tau(g) = g o y at t converges to g(y(t)). *)
Theorem taylor_series_germ (g : germ (J := multi_index d) (E := E)) t (Hx : in_half_radius (K := E) g (Ypt t)) :
  (rho <= germ_radius g)%Q -> in_interval (- Tm) Tm t ->
  vconverges_to (vsum (tterm (tau (germ_coeffs g)) t)) (germ_eval g (Ypt t) Hx).
Proof. intros Hg It. exact (ball_series_germ (Time := R) Ypt Ypt_ball g t Hx Hg (abs_tmax t It)). Qed.

(* The solution satisfies the ODE:  y_i'(t) = F_i(y(t))  for |t| <= T = 2 rho / (27 M). *)
Theorem germ_ode_solution i (Hi : (i < d)%nat) :
  is_derivative (Yv i) (fun t => germ_eval (F_germ i Hi) (Ypt t) (Ydom (F_germ i Hi) t (Qle_refl rho))) (- Tm) Tm.
Proof.
  pose proof (germ_ode_solution_on (Time := R) Ypt Ypt_ball i Hi
    (fun t => germ_eval (F_germ i Hi) (Ypt t) (Ydom (F_germ i Hi) t (Qle_refl rho)))
    (fun t Hx _ => vconverges_unique _ _ _ (germ_partial_converges (K := E) _ _ _) (germ_partial_converges (K := E) _ _ _))) as D.
  apply (is_derivative_ext_on (fun t => tuple_nth i (Ypt t) vzero) (fun t => germ_eval (F_germ i Hi) (Ypt t) (Ydom (F_germ i Hi) t (Qle_refl rho))) (Yv i) _ (- Tm) Tm).
  - intros t _. rewrite Ypt_nth by exact Hi. reflexivity.
  - intros t _. reflexivity.
  - refine (is_derivative_on_mono _ _ _ _ _ D). intros t It. exact (abs_tmax t It).
Qed.
End Correctness.
