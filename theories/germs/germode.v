(*
   Solution of y' = F(y), y(0) = 0 for a right-hand side F of germs

   F consists of germs over a complete normed algebra E with radius rho and bound M. The
   components of the formal solution are germs in time with radius 4 rho / (27 M),
   evaluated for |t| <= 2 rho / (27 M).

   Definitions:
     rad_t, tmax == the radius 4 rho / (27 M) of the solution, and half of it
     ygerm i, F_germ i == the solution component y_i and the right-hand side F_i as
         germs
     solution_component i t == the solution y_i(t), constant for |t| > tmax

   Main results:
     ode_local_solution : the solution satisfies y_i'(t) = F_i(y(t)) for |t| <= tmax,
         for time in a normed algebra acting on E
     ode_unique : if F is given near a solution y by germs with common rho and M, every
         solution that agrees with y at one point of [a, b] agrees with y on [a, b]
     solution_unique : the same for polynomial vector fields, without conditions
*)
From Stdlib Require Import ZArith QArith Qminmax Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean multiindex hurwitz formalsolution hurwitzcomp.
Require Import powers polynomial polyivp normedspace derivative powerseries odesolution germ polygerm germcomp.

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

Variable F : P^d.
Variables (rho M : Q).
Hypothesis (Hrho : (0 < rho)%Q) (HM : (0 < M)%Q).
Hypothesis HF : forall i, (i < d)%nat -> l1_bounded (F\_i) rho M.

Local Abbreviation tau := (taylor_map (lie_deriv F) hurwitz_const).

#[local] Instance lie_derivation : Derivation (lie_deriv F) := lie_deriv_derivation F.

Lemma tau_hom : SemiRingHom tau.
Proof. exact (solution_hom _ _ _ (proj1 (power_series_ode_formal_solution F))). Qed.
#[local] Existing Instance tau_hom.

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

Lemma y_zero i : (i < d)%nat -> tau (hurwitz_var i) 0%nat == 0.
Proof. intros Hi. exact (proj2 (power_series_solution_component F i Hi)). Qed.

Lemma dy_l1 i : (i < d)%nat -> l1_bounded (tau (F\_i)) rad_t (2 * M).
Proof. intros Hi. exact (@taylor_map_l1_bounded _ (multi_index d) (multi_index_IndexSet d) E _ _ _ _ _ _ F (F\_i) rho M M Hrho HM HF (HF i Hi)). Qed.

Lemma dy_coeff i n : (i < d)%nat -> tau (F\_i) n == tau (hurwitz_var i) (S n).
Proof. intros Hi. rewrite <- (proj1 (power_series_solution_component F i Hi) n), pdiff0_nat. reflexivity. Qed.

Lemma y_l1 i : (i < d)%nat -> l1_bounded (tau (hurwitz_var i)) rad_t bound_y.
Proof.
  intros Hi. apply l1_bounded_integral; [apply Qlt_le_weak, rad_t_pos|apply y_zero, Hi|].
  apply (l1_bounded_ext (tau (F\_i))); [intros n; rewrite pdiff0_nat; apply dy_coeff, Hi|apply dy_l1, Hi].
Qed.

Definition ygerm i (Hi : (i < d)%nat) : germ (J := nat) (E := E) :=
  {| germ_coeffs := tau (hurwitz_var i); germ_radius := rad_t; germ_bound := bound_y; germ_radius_pos := rad_t_pos; germ_l1 := y_l1 i Hi |}.

Definition F_germ i (Hi : (i < d)%nat) : germ (J := multi_index d) (E := E) :=
  {| germ_coeffs := F\_i; germ_radius := rho; germ_bound := M; germ_radius_pos := Hrho; germ_l1 := HF i Hi |}.

Lemma bound_y_half (g : germ (J := multi_index d) (E := E)) : (rho <= germ_radius g)%Q -> (bound_y <= germ_radius g / 2)%Q.
Proof.
  intros Hg. rewrite bound_y_eq. apply (Qle_trans _ (rho / 2)).
  - exact bound_half.
  - unfold Qdiv. apply Qmult_le_compat_r; [exact Hg|discriminate].
Qed.

Section Ball.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Lemma time_half_radius j (Hj : (j < d)%nat) (t : Time) : `|t| <= inject_Q tmax -> in_half_radius (ygerm j Hj) (time_point t).
Proof. intros Ht. apply in_half_radius_time. exact Ht. Qed.

Variable Y : Time -> E^d.
Hypothesis HY : forall t, `|t| <= inject_Q tmax -> forall j (Hj : (j < d)%nat) Hx,
  tuple_nth j (Y t) vzero == germ_eval (ygerm j Hj) (time_point t) Hx.

Lemma Y_bound j (Hj : (j < d)%nat) t : `|t| <= inject_Q tmax -> `|tuple_nth j (Y t) 0| <= inject_Q bound_y.
Proof. intros Ht. rewrite (HY t Ht j Hj (time_half_radius j Hj t Ht)). apply (germ_eval_bound (ygerm j Hj)). Qed.

Lemma Y_half_radius (g : germ (J := multi_index d) (E := E)) t : `|t| <= inject_Q tmax -> (rho <= germ_radius g)%Q ->
  in_half_radius (K := E) g (Y t).
Proof.
  intros Ht Hg j Hj. cbn [idx_dim multi_index_IndexSet] in Hj.
  apply (le_trans _ _ _ (Y_bound j Hj t Ht)). apply archimedean.Qle, bound_y_half, Hg.
Qed.

Theorem ode_local_solution i (Hi : (i < d)%nat) (G : Time -> E) :
  (forall t Hx, `|t| <= inject_Q tmax -> G t == germ_eval (F_germ i Hi) (Y t) Hx) ->
  is_derivative_on (fun t => `|t| <= inject_Q tmax) (fun t => tuple_nth i (Y t) 0%V) G.
Proof.
  intros HG.
  set (f' := {| germ_coeffs := tau (F\_i); germ_radius := rad_t; germ_bound := 2 * M; germ_radius_pos := rad_t_pos; germ_l1 := dy_l1 i Hi |}).
  apply (germ_eval_derivative (ygerm i Hi) f' (fun t => tuple_nth i (Y t) vzero) G (fun n => dy_coeff i n Hi) (Qle_refl rad_t)).
  - intros t Hx Ht. apply HY, Ht.
  - intros t Hx Ht. rewrite (HG t (Y_half_radius (F_germ i Hi) t Ht (Qle_refl rho)) Ht).
    symmetry. apply (comp_eval (d := d) (fun j => tau (hurwitz_var j)) rad_t bound_y rad_t_pos bound_y_nonneg y_zero y_l1 t (Y t) Ht).
    + intros j Hj. exists (ygerm j Hj), (time_half_radius j Hj t Ht). split; [reflexivity|symmetry; apply HY, Ht].
    + apply bound_y_half, Qle_refl.
    + intros n. exact (taylor_map_comp F (F\_i) n).
Qed.
End Ball.

Lemma sym_proj_half_radius i (Hi : (i < d)%nat) t :
  in_half_radius (ygerm i Hi)
    (time_point (K := R) (sym_proj (inject_Q tmax) t)).
Proof.
  apply (in_half_radius_time (K := R)). simpl germ_radius.
  apply (le_trans _ _ _ (sym_proj_abs _ (inject_Q_nonneg _ tmax_nonneg) t)). apply le_refl.
Qed.

Definition solution_component (i : nat) (t : R) : E :=
  match lt_dec i d with
  | left Hi => germ_eval (ygerm i Hi)
                 (time_point (K := R) (sym_proj (inject_Q tmax) t)) (sym_proj_half_radius i Hi t)
  | right _ => 0%V
  end.

Definition solution_tuple (t : R) : E^d := proj1_sig (seq_to_tuple (def := 0%V) (fun i => solution_component i t) d).

Lemma solution_tuple_nth i t : (i < d)%nat -> tuple_nth i (solution_tuple t) 0%V = solution_component i t.
Proof. intros Hi. unfold solution_tuple. destruct (seq_to_tuple _ d) as [y Hy]. apply Hy, Hi. Qed.

Local Abbreviation Tm := (inject_Q tmax : R).

Lemma sym_proj_tmax t : in_interval (- Tm) Tm t -> sym_proj Tm t == t.
Proof. intros It. apply sym_proj_id, It. Qed.

Lemma solution_tuple_germ t : `|t| <= inject_Q tmax -> forall j (Hj : (j < d)%nat) Hx,
  tuple_nth j (solution_tuple t) 0%V == germ_eval (ygerm j Hj) (time_point t) Hx.
Proof.
  intros Ht j Hj Hx. rewrite solution_tuple_nth by exact Hj. unfold solution_component. destruct (lt_dec j d) as [Hj'|C]; [|contradiction].
  assert (Hj' = Hj) by apply Peano_dec.le_unique. subst Hj'.
  apply germ_eval_time_proper, sym_proj_tmax, abs_interval. exact Ht.
Qed.

End Correctness.

(** * Uniqueness *)
Section Uniqueness.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing4: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.

Theorem ode_unique {d} (F : E^d -> E^d) a b (rho M : Q) y z s : (0 < rho)%Q ->
  (forall t, in_interval a b t -> exists c : E^d, `|y t - c| <= inject_Q (rho / 4) /\
     forall i, (i < d)%nat -> exists g : germ (J := multi_index d) (E := E),
       germ_radius g = rho /\ germ_bound g = M /\ forall v Hv, (F v)\_i == germ_eval g (v - c)%V Hv) ->
  ode_solution F a b y -> ode_solution F a b z ->
  in_interval a b s -> y s == z s -> forall t, in_interval a b t -> y t == z t.
Proof.
  intros Hr HF Dy Dz Is Es t It. apply vsub_eq.
  assert (Q4 : (0 < rho / 4)%Q) by (apply Qlt_shift_div_l; lra).
  assert (L0 : (0 <= Qmax 0 M / rho)%Q) by (apply Qle_shift_div_l; [exact Hr|rewrite Qmult_0_l; apply Q.le_max_l]).
  rewrite (gronwall_zero _ _ a b (Qmax 0 M / rho) (rho / 4) s (deriv_vsub _ _ _ _ _ Dy Dz) L0 Q4); auto;
    [rewrite norm_vzero; apply le_refl| |cbv beta; rewrite Es; apply vsub_diag].
  clear t It. intros t It Hu. cbv beta in *. destruct (HF t It) as [c [Hc G]].
  assert (Hy : `|y t - c| <= inject_Q (rho / 2)).
  { apply (le_trans _ _ _ Hc), archimedean.Qle.
    assert (Eq : (rho / 2 == rho / 4 + rho / 4)%Q) by field. rewrite Eq. lra. }
  assert (Hz : `|z t - c| <= inject_Q (rho / 2)).
  { apply (le_trans _ _ _ (norm_vsub_triangle _ (y t) _)). rewrite norm_vsub_sym.
    apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ Hu Hc)). rewrite <- archimedean.Qplus. apply archimedean.Qle.
    assert (Eq : (rho / 4 + rho / 4 == rho / 2)%Q) by field. rewrite Eq. apply Qle_refl. }
  apply max_norm_lub; [apply mul_pos_pos; [apply inject_Q_nonneg, L0|apply norm_nonneg]|]. intros i Hi.
  destruct (G i Hi) as [g [Er [EM Eg]]].
  assert (Dom : forall v : E^d, `|v - c| <= inject_Q (rho / 2) -> in_half_radius (K := E) g (v - c)%V).
  { intros v Hv k Hk. rewrite Er. apply (le_trans _ _ _ (norm_le_max_norm (CR := CR) (v - c)%V k Hk) Hv). }
  rewrite vsub_nth, !(tuple_nth_default (F _) i vzero 0 Hi) by exact Hi.
  rewrite (Eg (y t) (Dom _ Hy)), (Eg (z t) (Dom _ Hz)).
  apply (le_trans _ (inject_Q (germ_bound g / germ_radius g) * `|y t - z t|)).
  - apply germ_eval_lipschitz; [apply norm_nonneg|]. intros k Hk.
    apply (le_trans _ (`|tuple_nth k (y t - z t)%V vzero|)); [|apply (norm_le_max_norm (CR := CR)), Hk].
    rewrite !vsub_nth by exact Hk. set (u := tuple_nth k (y t) vzero). set (w := tuple_nth k (z t) vzero).
    unfold vsub at 2 3. rewrite vsub_vadd, vsub_diag, vadd0. apply le_refl.
  - rewrite Er, EM, !(mulC _ (`|y t - z t|)). apply mul_le_compat_pos; [apply norm_nonneg|]. apply archimedean.Qle.
    unfold Qdiv. apply Qmult_le_compat_r; [apply Q.le_max_r|apply Qinv_le_0_compat, Qlt_le_weak, Hr].
Qed.

(** A polynomial is a germ at 0 for every radius, so rho can be chosen from a bound on y *)
Theorem solution_unique d (p : (@mpoly E (S d))^(S d)) a b y z s :
  ode_solution (poly_field p) a b y -> ode_solution (poly_field p) a b z ->
  in_interval a b s -> y s == z s -> forall t, in_interval a b t -> y t == z t.
Proof.
  intros Dy Dz. destruct (differentiable_bounded _ _ _ _ Dy) as [B [B0 HB]].
  set (rho := (4 * (B + 1))%Q). assert (Hr : (0 < rho)%Q) by (unfold rho; lra).
  set (M := qupper (mpoly_vec_norm (inject_Q rho) p)).
  set (P := tuple_map (derivatives (eval_at (0 : E^(S d))) (S d)) p).
  assert (Rn : 0 <= (inject_Q rho : R)) by (apply inject_Q_nonneg; lra).
  assert (HP : forall i, (i < S d)%nat -> l1_bounded (P\_i) rho M).
  { intros i Hi L HL. unfold P. rewrite (tuple_map_nth _ p i 0 0 Hi).
    apply (le_trans _ _ _ (derivatives_l1 d (inject_Q rho) rho (p\_i) L Rn (npow_inject_Qpower rho) HL)).
    apply (le_trans _ _ _ (mpoly_vec_norm_nth _ p i Hi)). apply qupper_spec. }
  apply (ode_unique (poly_field p) a b rho M y z s Hr); auto. intros t It. exists 0%V. split.
  - rewrite vsub_vzero. apply (le_trans _ _ _ (HB t It)), archimedean.Qle.
    apply Qle_shift_div_l; [reflexivity|]. unfold rho. lra.
  - intros i Hi. exists (F_germ P rho M Hr HP i Hi). split; [reflexivity|split; [reflexivity|]].
    intros v Hv. rewrite poly_field_nth by exact Hi.
    rewrite (poly_germ_eval d (F_germ P rho M Hr HP i Hi) (p\_i)).
    + apply (pmeval_proper2 _ _ _ (reflexivity _)). symmetry. apply vsub_vzero.
    + intros a'. cbn [F_germ germ_coeffs]. unfold P. rewrite (tuple_map_nth _ p i 0 0 Hi). reflexivity.
Qed.
End Uniqueness.
