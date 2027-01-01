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
     germs_at F c rho M == F is given by germs around c with radius rho and bound M
     analytic_at F c == F is given by germs around c

   Main results:
     ode_local_solution : the series y_i solve y' = F(y), y(0) = 0 for |t| <= 2 rho / (27 M)
     ode_local_solution_exists : there is a solution with y(0) = y0 for real |t| <= 2 rho / (27 M)
     ode_local_solution_unique : every solution through y0 at time s agrees with the local
         solution y0 + u(t - s) on its whole domain |t - s| <= tmax
     ode_unique_steps : solutions that agree at t_0 agree on [t_0, t_n], if each step is within
         the domain of the local solution at t_k
     solution_unique : for polynomial vector fields, two solutions that agree at one point agree
         on [a, b]
     ode_solution_analytic : if F is given by germs around every y(s), the solution y is analytic
     ode_steps_analytic : under the assumptions of ode_unique_steps, the solution is analytic
*)
From Stdlib Require Import ZArith QArith Qminmax Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals Reals.Abstract.ConstructiveMinMax.
Require Import tuple algebra archimedean multiindex hurwitz formalsolution hurwitzcomp.
Require Import powers mpolynomial polyivp normedspace derivative powerseries odesolution polyode germ germeval solutionbounds polygerm germcomp analytic.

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

Lemma tmax_pos : (0 < tmax)%Q.
Proof. unfold tmax. pose proof rad_t_pos. apply Qlt_shift_div_l; lra. Qed.

Lemma tmax_nonneg : (0 <= tmax)%Q.
Proof. apply Qlt_le_weak, tmax_pos. Qed.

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

Lemma germ_eval_time_zero (g : germ (J := nat) (E := E)) Hx :
  germ_coeffs g 0%nat == 0 ->
  germ_eval g (time_point (0 : Time)) Hx == 0%V.
Proof.
  intros G0. symmetry. apply (germ_eval_unique _ _ _ _ 0). intros N.
  rewrite germ_partial_tterm, (vsum_ext _ (fun _ => 0%V)), vsum_vzero, vsub_diag, norm_vzero.
  - rewrite Q0. setoid_replace (npow inv2 N * 0) with (0 : R) by ring. apply le_refl.
  - intros [|n] _; unfold tterm; cbn [act_pow].
    + rewrite G0, alg_zero. apply vscale_vzero.
    + rewrite act_zero. apply vscale_vzero.
Qed.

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

Lemma ode_local_solution_component i (Hi : (i < d)%nat) (G : Time -> E) :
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

Lemma Y_zero : Y 0 == 0%V.
Proof.
  assert (T0 : norm (0 : Time) <= inject_Q tmax).
  { rewrite alg_zero, norm_vzero. apply inject_Q_nonneg, tmax_nonneg. }
  apply (tuple_nth_ext' _ _ vzero vzero). intros j Hj.
  rewrite vzero_nth by exact Hj.
  rewrite (HY 0 T0 j Hj (time_half_radius j Hj 0 T0)).
  apply germ_eval_time_zero. exact (y_zero j Hj).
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

(** * The local solution *)
Section LocalSolution.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K} `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.

Lemma tmax_eq (rho M : Q) : (0 < M)%Q -> (2 * rho / (27 * M) == tmax rho M)%Q.
Proof. intros HM. unfold tmax, rad_t. field. lra. Qed.

Theorem ode_local_solution {d} (F : (H[multi_index d, E])^d) (rho M : Q)
  (Hrho : (0 < rho)%Q)
  (HM : (0 < M)%Q)
  (HF : forall i, (i < d)%nat -> l1_bounded (F\_i) rho M)
  (f : E^d -> E^d) (y : K -> E^d) :
  (forall i (Hi : (i < d)%nat) x Hx,
     (f x)\_i == germ_eval (F_germ F rho M Hrho HF i Hi) x Hx) ->
  (forall i (Hi : (i < d)%nat) t Hx, `|t| <= inject_Q (2 * rho / (27 * M)) ->
     (y t)\_i == germ_eval (ygerm F rho M Hrho HM HF i Hi) (time_point t) Hx) ->
  ivp_solution_on (fun t => `|t| <= inject_Q (2 * rho / (27 * M))) f 0 0%V y.
Proof.
  intros Hf Hy.
  assert (Hy' : forall t, `|t| <= inject_Q (tmax rho M) -> forall i (Hi : (i < d)%nat) Hx,
    tuple_nth i (y t) 0%V == germ_eval (ygerm F rho M Hrho HM HF i Hi) (time_point t) Hx).
  { intros t Ht i Hi Hx. rewrite <- (tmax_eq rho M HM) in Ht.
    rewrite (tuple_nth_default (y t) i 0%V 0 Hi). apply Hy, Ht. }
  split; [exact (Y_zero F rho M Hrho HM HF y Hy')|].
  apply (is_derivative_on_mono (fun t => `|t| <= inject_Q (tmax rho M))).
  { intros t Ht. rewrite <- (tmax_eq rho M HM). exact Ht. }
  apply (snd (is_derivative_on_components _ _ _)). intros i Hi.
  apply (ode_local_solution_component F rho M Hrho HM HF y Hy' i Hi).
  intros t Hx _. rewrite (tuple_nth_default (f _) i 0%V 0 Hi). apply Hf.
Qed.
End LocalSolution.

(** * Uniqueness *)
(* finitely many properties that hold for small r and large M hold for a common r and M *)
Lemma common_bounds (P : nat -> Q -> Q -> Type) d :
  (forall i r r' M M', (0 < r')%Q -> (r' <= r)%Q -> (M <= M')%Q -> P i r M -> P i r' M') ->
  (forall i, (i < d)%nat -> { r : Q & { M : Q & ((0 < r)%Q * P i r M)%type } }) ->
  { r : Q & { M : Q & ((0 < r)%Q * (0 < M)%Q * (forall i, (i < d)%nat -> P i r M))%type } }.
Proof.
  intros Mono. induction d as [|d IH]; intros H.
  - exists 1%Q, 1%Q. split; [split; reflexivity|]. intros i Hi. exfalso. lia.
  - destruct (IH (fun i Hi => H i (Nat.lt_lt_succ_r _ _ Hi))) as [r [M [[r0 M0] B]]]. destruct (H d (Nat.lt_succ_diag_r d)) as [r1 [M1 [r1p B1]]].
    pose proof (Q.min_glb_lt _ _ _ r0 r1p) as m0. exists (Qmin r r1), (Qmax M M1). split; [split; [exact m0|]|].
    + apply (Qlt_le_trans _ _ _ M0), Q.le_max_l.
    + intros i Hi. destruct (Nat.eq_dec i d) as [->|Ne].
      * apply (Mono d r1 _ M1 _ m0); [apply Q.le_min_r|apply Q.le_max_r|exact B1].
      * apply (Mono i r _ M _ m0); [apply Q.le_min_l|apply Q.le_max_l|apply B; lia].
Qed.

Section AnalyticAt.
Context `{CR : ConstructiveReals}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.

Definition germs_at {d} (F : E^d -> E^d) (c : E^d) (rho M : Q) : Type :=
  forall i, (i < d)%nat ->
    { g : germ (J := multi_index d) (E := E) | germ_radius g = rho /\ germ_bound g = M /\
      forall (x : E^d) Hx, (F x)\_i == germ_eval (H := multi_index_IndexSet d) (K := E) g (x - c)%V Hx }.

Definition analytic_at {d} (F : E^d -> E^d) (c : E^d) : Type :=
  forall i, (i < d)%nat ->
    { g : germ (J := multi_index d) (E := E) |
      forall (x : E^d) Hx, (F x)\_i == germ_eval (H := multi_index_IndexSet d) (K := E) g (x - c)%V Hx }.

End AnalyticAt.

Section Uniqueness.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing4: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.

Lemma norm_half_radius {d} (g : germ (J := multi_index d) (E := E)) (v : E^d) : `|v| <= inject_Q (germ_radius g / 2) -> in_half_radius (K := E) g v.
Proof. intros Hv k Hk. exact (le_trans _ _ _ (norm_le_max_norm (CR := CR) v k Hk) Hv). Qed.

(* uniqueness on [a, b] if one of the solutions stays strictly inside a ball where F is given by germs *)
Lemma ode_unique_near {d} (F : E^d -> E^d) (c : E^d) (rho M q : Q) a b y z s : (q < rho / 2)%Q ->
  (forall i, (i < d)%nat -> exists g : germ (J := multi_index d) (E := E), germ_radius g = rho /\ germ_bound g = M /\
     forall (x : E^d) Hx, (F x)\_i == germ_eval (H := multi_index_IndexSet d) (K := E) g (x - c)%V Hx) ->
  ode_solution F a b y -> ode_solution F a b z -> (forall t, in_interval a b t -> `|y t - c| <= inject_Q q) ->
  in_interval a b s -> y s == z s -> forall t, in_interval a b t -> y t == z t.
Proof.
  intros Hq HF Dy Dz HD Is Es t It. apply vsub_eq.
  rewrite (gronwall_zero _ _ a b (Qmax 0 (M / rho)) (rho / 2 - q) s (deriv_vsub _ _ _ _ _ Dy Dz) (Q.le_max_l _ _) ltac:(lra)); auto;
    [rewrite norm_vzero; apply le_refl| |cbv beta; rewrite Es; apply vsub_diag].
  clear t It. intros t It Hu. cbv beta in *.
  assert (Yt : `|y t - c| <= inject_Q (rho / 2)) by (apply (le_trans _ _ _ (HD t It)), archimedean.Qle; lra).
  assert (Zt : `|z t - c| <= inject_Q (rho / 2)).
  { apply (le_trans _ _ _ (norm_vsub_triangle _ (y t) _)). rewrite norm_vsub_sym.
    apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ Hu (HD t It))). rewrite <- archimedean.Qplus. apply archimedean.Qle. lra. }
  apply max_norm_lub; [apply mul_pos_pos; [apply inject_Q_nonneg, Q.le_max_l|apply norm_nonneg]|]. intros i Hi.
  destruct (HF i Hi) as [g [Er [EM Eg]]]. rewrite <- Er in Yt, Zt.
  rewrite vsub_nth, !(tuple_nth_default (F _) i vzero 0 Hi) by exact Hi.
  rewrite (Eg _ (norm_half_radius g _ Yt)), (Eg _ (norm_half_radius g _ Zt)).
  apply (le_trans _ (inject_Q (germ_bound g / germ_radius g) * `|y t - z t|)).
  - apply germ_eval_lipschitz; [apply norm_nonneg|]. intros k Hk.
    apply (le_trans _ (`|tuple_nth k (y t - z t)%V vzero|)); [|apply (norm_le_max_norm (CR := CR)), Hk].
    rewrite !vsub_nth by exact Hk. set (u := tuple_nth k (y t) vzero). set (w := tuple_nth k (z t) vzero).
    unfold vsub at 2 3. rewrite vsub_vadd, vsub_diag, vadd0. apply le_refl.
  - rewrite Er, EM, !(mulC _ (`|y t - z t|)). apply mul_le_compat_pos; [apply norm_nonneg|]. apply archimedean.Qle, Q.le_max_r.
Qed.

(* germs with a common radius and bound as a tuple of series *)
Lemma germs_tuple {d} (F : E^d -> E^d) (y0 : E^d) (rho M : Q) (Hr : (0 < rho)%Q) :
  germs_at F y0 rho M ->
  { f : (H[multi_index d, E])^d & { Hf : forall i, (i < d)%nat -> l1_bounded (f\_i) rho M |
     forall i (Hi : (i < d)%nat) (x : E^d) Hx, (F x)\_i == germ_eval (H := multi_index_IndexSet d) (K := E) (F_germ f rho M Hr Hf i Hi) (x - y0)%V Hx } }.
Proof.
  intros G.
  destruct (seq_to_tuple (def := 0) (fun j => match lt_dec j d with left Hj => germ_coeffs (proj1_sig (G j Hj)) | right _ => 0 end) d) as [f Ef].
  assert (Ef' : forall j (Hj : (j < d)%nat), f\_j = germ_coeffs (proj1_sig (G j Hj))).
  { intros j Hj. rewrite (Ef j Hj). destruct (lt_dec j d) as [Hj'|]; [|contradiction]. rewrite (Peano_dec.le_unique _ _ Hj' Hj). reflexivity. }
  assert (Hf : forall j, (j < d)%nat -> l1_bounded (f\_j) rho M).
  { intros j Hj. rewrite (Ef' j Hj). destruct (G j Hj) as [g [Er [EM Eg]]]. cbn [proj1_sig]. rewrite <- Er, <- EM. apply germ_bounded. }
  exists f, Hf.
  intros j Hj x Hx. pose proof (Ef' j Hj) as Efj. destruct (G j Hj) as [g [Er [EM Eg]]]. cbn [proj1_sig] in Efj.
    assert (Hx' : in_half_radius (K := E) g (x - y0)%V) by (intros k Hk; rewrite Er; exact (Hx k Hk)).
    rewrite (Eg x Hx'). apply germ_eval_ext; [intros a'; rewrite <- Efj; reflexivity|reflexivity].
Qed.

(* germs of the components of F around y0 can be given the same radius and bound *)
Lemma common_germs {d} (F : E^d -> E^d) (y0 : E^d) :
  analytic_at F y0 ->
  { rho : Q & { M : Q & ((0 < rho)%Q * (0 < M)%Q * germs_at F y0 rho M)%type } }.
Proof.
  intros HF. apply (common_bounds (fun j rho M => { g : germ (J := multi_index d) (E := E) | germ_radius g = rho /\ germ_bound g = M /\
    forall (x : E^d) Hx, (F x)\_j == germ_eval (H := multi_index_IndexSet d) (K := E) g (x - y0)%V Hx }) d).
  { intros j r r' m m' r0 Rr Mm [g [Er [EM Eg]]].
    assert (B : l1_bounded (germ_coeffs g) r' m').
    { apply (l1_bounded_bound_le _ _ m _ Mm), (l1_bounded_radius_le _ r); [apply Qlt_le_weak, r0|exact Rr|]. rewrite <- Er, <- EM. apply germ_bounded. }
    exists {| germ_coeffs := germ_coeffs g; germ_radius := r'; germ_bound := m'; germ_radius_pos := r0; germ_l1 := B |}.
    split; [reflexivity|split; [reflexivity|]]. intros x Hx.
    assert (Hx' : in_half_radius (K := E) g (x - y0)%V).
    { intros k Hk. apply (le_trans _ _ _ (Hx k Hk)), archimedean.Qle. cbn [germ_radius]. rewrite Er. unfold Qdiv. apply Qmult_le_compat_r; [exact Rr|discriminate]. }
    rewrite (Eg x Hx'). apply germ_eval_ext; reflexivity. }
  { intros j Hj. destruct (HF j Hj) as [g Eg]. exists (germ_radius g), (germ_bound g). split; [apply germ_radius_pos|]. exists g. auto. }
Qed.

Lemma solution_tuple_bound {d} (f : (H[multi_index d, E])^d) (rho M : Q) (Hrho : (0 < rho)%Q) (HM : (0 < M)%Q)
  (Hf : forall i, (i < d)%nat -> l1_bounded (f\_i) rho M) (v : R) : `|v| <= inject_Q (tmax rho M) ->
  `|solution_tuple f rho M Hrho HM Hf v| <= inject_Q (bound_y rho M).
Proof.
  intros Hv. apply max_norm_lub; [apply inject_Q_nonneg, bound_y_nonneg; assumption|]. intros j Hj.
  exact (Y_bound f rho M Hrho HM Hf _ (solution_tuple_germ f rho M Hrho HM Hf) j Hj v Hv).
Qed.

Lemma solution_tuple_correct {d} (f : (H[multi_index d, E])^d) (rho M : Q) (Hrho : (0 < rho)%Q) (HM : (0 < M)%Q)
  (Hf : forall i, (i < d)%nat -> l1_bounded (f\_i) rho M) (F : E^d -> E^d) (y0 : E^d) :
  (forall i (Hi : (i < d)%nat) (x : E^d) Hx,
     (F x)\_i == germ_eval (H := multi_index_IndexSet d) (K := E) (F_germ f rho M Hrho Hf i Hi) (x - y0)%V Hx) ->
  ivp_solution_on (NormedModule0 := scalar_module) (fun t => `|t| <= inject_Q (tmax rho M)) F 0 y0
    (fun t => (y0 + solution_tuple f rho M Hrho HM Hf t)%V).
Proof.
  intros HF. set (u := solution_tuple f rho M Hrho HM Hf).
  pose proof (solution_tuple_germ f rho M Hrho HM Hf) as Hu. fold u in Hu.
  pose proof (solution_tuple_bound f rho M Hrho HM Hf) as Bu. fold u in Bu.
  split.
  - rewrite (Y_zero f rho M Hrho HM Hf u Hu). apply vadd0.
  - apply is_derivative_on_vadd_const.
    apply (snd (is_derivative_on_components (NormedModule0 := scalar_module)
      (fun t => `|t| <= inject_Q (tmax rho M)) u (fun t => F (y0 + u t)%V))). intros i Hi.
    apply (ode_local_solution_component f rho M Hrho HM Hf u Hu i Hi).
    intros t Hx Ht. rewrite (tuple_nth_default (F _) i vzero 0 Hi).
    assert (Ed : (y0 + u t - y0 == u t)%V) by apply vsub_vadd_l.
    assert (Ht' : in_half_radius (K := E) (F_germ f rho M Hrho Hf i Hi) (y0 + u t - y0)%V).
    { apply norm_half_radius. rewrite Ed.
      apply (le_trans _ _ _ (Bu t Ht)), archimedean.Qle.
      apply (bound_y_half rho M); try assumption. apply Qle_refl. }
    rewrite (HF i Hi _ Ht'). apply germ_eval_ext; [reflexivity|].
    intros k Hk. apply (tuple_nth_proper k _ _ Ed). reflexivity.
Qed.

Theorem ode_local_solution_exists {d} (F : E^d -> E^d) (y0 : E^d) (rho M : Q) :
  (0 < rho)%Q ->
  (0 < M)%Q ->
  germs_at F y0 rho M ->
  { y : R -> E^d &
    ivp_solution_on (NormedModule0 := scalar_module) (fun t => `|t| <= inject_Q (2 * rho / (27 * M))) F 0 y0 y }.
Proof.
  intros Hrho HM G. destruct (germs_tuple F y0 rho M Hrho G) as [f [Hf HF]].
  exists (fun t => (y0 + solution_tuple f rho M Hrho HM Hf t)%V).
  destruct (solution_tuple_correct f rho M Hrho HM Hf F y0 HF) as [Y0 Dy].
  split; [exact Y0|]. refine (is_derivative_on_mono _ _ _ _ _ Dy).
  intros t Ht. rewrite <- (tmax_eq rho M HM). exact Ht.
Qed.

(** The local solution y0 + u(t - s) is the only solution through y0 at time s, on its whole domain *)
Theorem ode_local_solution_unique {d} (f : (H[multi_index d, E])^d) (rho M : Q) (Hrho : (0 < rho)%Q) (HM : (0 < M)%Q)
  (Hf : forall i, (i < d)%nat -> l1_bounded (f\_i) rho M) (F : E^d -> E^d) (y0 : E^d) a b (y : R -> E^d) s :
  (forall i (Hi : (i < d)%nat) (x : E^d) Hx, (F x)\_i == germ_eval (H := multi_index_IndexSet d) (K := E) (F_germ f rho M Hrho Hf i Hi) (x - y0)%V Hx) ->
  ode_solution F a b y ->
  in_interval a b s ->
  y s == y0 ->
  forall t, in_interval a b t ->
  `|t - s| <= inject_Q (tmax rho M) ->
  y t == (y0 + solution_tuple f rho M Hrho HM Hf (t - s))%V.
Proof.
  intros HF Dy Is Ey t It Ht. set (u := solution_tuple f rho M Hrho HM Hf). set (Tm := inject_Q (tmax rho M) : R) in *.
  pose proof (solution_tuple_germ f rho M Hrho HM Hf) as Hu. fold u in Hu.
  pose proof (solution_tuple_bound f rho M Hrho HM Hf) as Bu. fold u Tm in Bu.
  assert (Bh : (bound_y rho M < rho / 2)%Q).
  { rewrite (bound_y_eq rho M HM). apply Qlt_shift_div_l; [reflexivity|]. assert (Eq : (8 * rho / 27 * 2 == rho * Qmake 16 27)%Q) by field. rewrite Eq. lra. }
  destruct (solution_tuple_correct f rho M Hrho HM Hf F y0 HF) as [U0 Du]. fold u Tm in U0, Du.
  assert (Dz : ode_solution F (s - Tm) (s + Tm) (fun t => (y0 + u (t - s))%V)).
  { apply (is_derivative_shift (fun t => (y0 + u t)%V) (fun t => F (y0 + u t)%V) s).
    refine (is_derivative_on_mono _ _ _ _ _ Du). intros v [V0 V1]. apply abs_between; assumption. }
  assert (T0 : 0 <= Tm) by apply inject_Q_nonneg, (tmax_nonneg rho M Hrho HM).
  assert (Dom : forall v, `|v - s| <= Tm -> s - Tm <= v /\ v <= s + Tm).
  { intros v Hv. destruct (abs_interval _ _ Hv) as [Hl Hr]. split; apply sub_le.
    - setoid_replace (v - (s - Tm)) with (v - s - - Tm) by ring. apply sub_nonneg, Hl.
    - setoid_replace (s + Tm - v) with (Tm - (v - s)) by ring. apply sub_nonneg, Hr. }
  assert (N0 : `|0 : R| <= Tm) by (assert (N : `|0 : R| == 0) by exact (proj2 (abs_zero 0) (reflexivity _)); rewrite N; exact T0).
  assert (Ss : s - s == 0) by ring. assert (Hs : `|s - s| <= Tm) by (setoid_replace (s - s) with (0 : R) by ring; exact N0).
  assert (Z0 : (y0 + u (s - s))%V == y s).
  { rewrite Ey. transitivity (y0 + 0)%V; [|apply vadd0]. apply vadd_proper; [reflexivity|]. apply (tuple_nth_ext' _ _ vzero vzero). intros j Hj.
    rewrite (Hu (s - s) Hs j Hj (time_half_radius f rho M Hrho HM Hf j Hj _ Hs)).
    rewrite (germ_eval_time_proper (K := R) (ygerm f rho M Hrho HM Hf j Hj) (s - s) 0 _ (time_half_radius f rho M Hrho HM Hf j Hj 0 N0) Ss).
    rewrite vzero_nth by exact Hj. apply germ_eval_time_zero. exact (y_zero f j Hj). }
  symmetry. apply (ode_unique_near F y0 rho M (bound_y rho M) (CRmax a (s - Tm)) (CRmin b (s + Tm)) (fun t => (y0 + u (t - s))%V) y s Bh).
  - intros j Hj. exists (F_germ f rho M Hrho Hf j Hj). split; [reflexivity|split; [reflexivity|exact (HF j Hj)]].
  - exact (solution_restrict _ _ _ _ _ _ (CRmax_r _ _) (CRmin_r _ _) Dz).
  - exact (solution_restrict _ _ _ _ _ _ (CRmax_l _ _) (CRmin_l _ _) Dy).
  - intros v [V0 V1]. rewrite vsub_vadd_l. apply Bu, abs_between; apply sub_le.
    + setoid_replace (v - s - - Tm) with (v - (s - Tm)) by ring. apply sub_nonneg, (le_trans _ _ _ (CRmax_r _ _) V0).
    + setoid_replace (Tm - (v - s)) with (s + Tm - v) by ring. apply sub_nonneg, (le_trans _ _ _ V1 (CRmin_r _ _)).
  - split; [apply CRmax_lub; [apply Is|apply Dom, Hs]|apply CRmin_glb; [apply Is|apply Dom, Hs]].
  - exact Z0.
  - split; [apply CRmax_lub; [apply It|apply Dom, Ht]|apply CRmin_glb; [apply It|apply Dom, Ht]].
Qed.

(** Uniqueness extends to finitely many steps, each on the domain of the local solution *)
Theorem ode_unique_steps {d} (F : E^d -> E^d) (t : nat -> R) n (y z : R -> E^d) :
  (forall k, (k < n)%nat -> t k <= t (S k)) ->
  (forall k, (k < n)%nat -> { rho : Q & { M : Q & ((0 < rho)%Q * (0 < M)%Q * (t (S k) - t k <= inject_Q (tmax rho M)) *
     germs_at F (y (t k)) rho M)%type } }) ->
  ode_solution F (t 0%nat) (t n) y ->
  ode_solution F (t 0%nat) (t n) z ->
  y (t 0%nat) == z (t 0%nat) ->
  forall s, in_interval (t 0%nat) (t n) s ->
  y s == z s.
Proof.
  intros Mono G. induction n as [|n IH]; intros Dy Dz E0 s Is.
  - assert (Es : s == t 0%nat) by (apply le_anti_sym; apply Is). assert (I0 : in_interval (t 0%nat) (t 0%nat) (t 0%nat)) by (split; apply le_refl).
    rewrite (deriv_proper _ _ _ _ Dy s _ Is I0 Es), (deriv_proper _ _ _ _ Dz s _ Is I0 Es). exact E0.
  - assert (T0 : forall m, (m <= n)%nat -> t 0%nat <= t m).
    { induction m as [|m IHm]; intros Hm; [apply le_refl|]. apply (le_trans _ (t m)); [apply IHm; lia|apply Mono; lia]. }
    specialize (T0 n (le_n n)). pose proof (Mono n (Nat.lt_succ_diag_r n)) as Tn.
    pose proof (IH (fun k Hk => Mono k (Nat.lt_lt_succ_r _ _ Hk)) (fun k Hk => G k (Nat.lt_lt_succ_r _ _ Hk))
      (solution_restrict _ _ _ _ _ _ (le_refl _) Tn Dy) (solution_restrict _ _ _ _ _ _ (le_refl _) Tn Dz) E0) as U.
    apply vsub_eq. apply (le_cases s (t n)); intros S0.
    + rewrite (U s (conj (proj1 Is) S0)), vsub_diag, norm_vzero. apply le_refl.
    + destruct (G n (Nat.lt_succ_diag_r n)) as [rho [M [[[Hr HM] Ht] Gn]]]. destruct (germs_tuple F (y (t n)) rho M Hr Gn) as [f [Hf HF]].
      assert (In : in_interval (t 0%nat) (t (S n)) (t n)) by (split; assumption).
      assert (Hs : `|s - t n| <= inject_Q (tmax rho M)).
      { change (abs (s - t n) <= inject_Q (tmax rho M)). rewrite (abs_pos _ (sub_nonneg _ _ S0)). apply (le_trans _ (t (S n) - t n)); [apply le_plus_compat, Is|exact Ht]. }
      rewrite (ode_local_solution_unique f rho M Hr HM Hf F _ _ _ y (t n) HF Dy In (reflexivity _) s Is Hs).
      rewrite (ode_local_solution_unique f rho M Hr HM Hf F _ _ _ z (t n) HF Dz In (symmetry (U (t n) (conj T0 (le_refl _)))) s Is Hs).
      rewrite vsub_diag, norm_vzero. apply le_refl.
Qed.

(** A polynomial is a germ at 0 for every radius, so rho can be chosen from a bound on y *)
Theorem solution_unique d (p : (@mpoly E (S d))^(S d)) a b y z s :
  ode_solution (poly_field p) a b y ->
  ode_solution (poly_field p) a b z ->
  in_interval a b s ->
  y s == z s ->
  forall t, in_interval a b t ->
  y t == z t.
Proof.
  intros Dy Dz. destruct (differentiable_bounded _ _ _ _ Dy) as [B [B0 HB]].
  set (rho := (2 * (B + 1))%Q). assert (Hr : (0 < rho)%Q) by (unfold rho; lra).
  set (M := qupper (mpoly_vec_norm (inject_Q rho) p)).
  assert (Rn : 0 <= (inject_Q rho : R)) by (apply inject_Q_nonneg; lra).
  apply (ode_unique_near (poly_field p) 0%V rho M B); auto.
  - assert (Eq : (rho / 2 == B + 1)%Q) by (unfold rho; field). rewrite Eq. lra.
  - intros i Hi. assert (HT : l1_bounded (derivatives (eval_at (0 : E^(S d))) (S d) (p\_i)) rho M).
    { intros L HL. apply (le_trans _ _ _ (derivatives_l1 d (inject_Q rho) rho (p\_i) L Rn (npow_inject_Qpower rho) HL)).
      apply (le_trans _ _ _ (mpoly_vec_norm_nth _ p i Hi)), qupper_spec. }
    set (g := {| germ_coeffs := _; germ_radius := rho; germ_bound := M; germ_radius_pos := Hr; germ_l1 := HT |}).
    exists g. split; [reflexivity|split; [reflexivity|]]. intros x Hx. rewrite poly_field_nth by exact Hi.
    rewrite (poly_germ_eval d g (p\_i)) by reflexivity. apply (pmeval_proper2 _ _ _ (reflexivity _)). symmetry. apply vsub_vzero.
  - intros t It. rewrite vsub_vzero. exact (HB t It).
Qed.
End Uniqueness.

(** * Analyticity of solutions *)
Section SolutionAnalytic.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing5: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.

Theorem ode_solution_analytic {d} (F : E^d -> E^d) a b (y : R -> E^d) :
  ode_solution F a b y ->
  (forall s, in_interval a b s -> analytic_at F (y s)) ->
  forall i, (i < d)%nat ->
  analytic_on (J := nat) (K := R) (fun t => in_interval a b (t\_0)) (fun t => (y (t\_0))\_i).
Proof.
  intros Dy HF i Hi c Ic. set (s := c\_0) in *.
  set (y0 := y s). destruct (common_germs F y0 (HF s Ic)) as [rho [M [[Hr M0] G]]].
  destruct (germs_tuple F y0 rho M Hr G) as [f [Hf HF']].
  set (u := solution_tuple f rho M Hr M0 Hf).
  set (g1 := germ_const (E := E) (rad_t rho M) (rad_t_pos rho M Hr M0) (y0\_i)). set (g2 := ygerm f rho M Hr M0 Hf i Hi).
  exists (germ_add g1 g2). intros x Hx Ix. set (h := x\_0 - s).
  assert (Hh : `|h| <= inject_Q (tmax rho M)).
  { specialize (Hx 0%nat ltac:(cbn; lia)). rewrite vsub_nth in Hx by (cbn; lia). apply (le_trans _ _ _ Hx), archimedean.Qle.
    cbn [germ_add germ_radius g1 g2 germ_const ygerm]. unfold tmax, Qdiv. apply Qmult_le_compat_r; [apply Q.le_min_l|discriminate]. }
  pose proof (ode_local_solution_unique f rho M Hr M0 Hf F y0 a b y s HF' Dy Ic (reflexivity _) (x\_0) Ix Hh) as Key. fold u h in Key.
  pose proof (in_half_radius_time (K := R) g1 h Hh) as G1. pose proof (in_half_radius_time (K := R) g2 h Hh) as G2.
  rewrite (germ_eval_ext _ (germ_add g1 g2) _ (time_point h) Hx (coords_le_min _ _ _ G1 G2)); [|reflexivity|].
  - rewrite (germ_eval_add g1 g2 _ G1 G2). unfold g1 at 1. rewrite germ_const_eval.
    assert (U2 : tuple_nth i (u h) 0%V == germ_eval g2 (time_point h) G2) by exact (solution_tuple_germ f rho M Hr M0 Hf h Hh i Hi G2). rewrite <- U2.
    transitivity (tuple_nth i (y0 + u h)%V 0%V).
    + transitivity (tuple_nth i (y (x\_0)) 0%V); [rewrite (tuple_nth_default (y (x\_0)) i 0 0%V Hi); reflexivity|]. apply (tuple_nth_proper i _ _ Key). reflexivity.
    + rewrite vadd_nth, (tuple_nth_default y0 i 0%V 0 Hi) by exact Hi. reflexivity.
  - intros k Hk. cbn in Hk. assert (k = 0%nat) as -> by lia. rewrite vsub_nth by (cbn; lia). reflexivity.
Qed.

(* where y agrees with the local solution at time c, F is also given by germs around y(s) *)
Lemma germs_along_solution {d} (F : E^d -> E^d) (rho M : Q) a b (y : R -> E^d) c s : (0 < rho)%Q -> (0 < M)%Q ->
  germs_at F (y c) rho M ->
  ode_solution F a b y -> in_interval a b c -> in_interval a b s -> `|s - c| <= inject_Q (tmax rho M) ->
  analytic_at F (y s).
Proof.
  intros Hr HM G Dy Ic Is Hsc i Hi. destruct (germs_tuple F (y c) rho M Hr G) as [f [Hf HF]].
  pose proof (ode_local_solution_unique f rho M Hr HM Hf F _ _ _ y c HF Dy Ic (reflexivity _) s Is Hsc) as Ys.
  set (v := (y s - y c)%V).
  assert (Hc : `|v| <= inject_Q (bound_y rho M)) by (unfold v; rewrite Ys, vsub_vadd_l; apply solution_tuple_bound, Hsc).
  rewrite (bound_y_eq rho M HM) in Hc.
  assert (Hc' : in_half_radius (K := E) (F_germ f rho M Hr Hf i Hi) v).
  { apply norm_half_radius, (le_trans _ _ _ Hc), archimedean.Qle. cbn [F_germ germ_radius]. exact (bound_half rho Hr). }
  exists (germ_expansion (K := E) (F_germ f rho M Hr Hf i Hi) v Hc'). intros x Hx.
  assert (Hx' : in_half_radius (K := E) (F_germ f rho M Hr Hf i Hi) (x - y c)%V).
  { intros j Hj. rewrite (vsub_nth _ _ _ Hj).
    rewrite (vsub_split _ (tuple_nth j (y s) vzero)).
    apply (le_trans _ _ _ (norm_triangle _ _)).
    pose proof (Hx j Hj) as H1. rewrite (vsub_nth _ _ _ Hj) in H1.
    pose proof (le_trans _ _ _ (norm_le_max_norm (CR := CR) v j Hj) Hc) as H2. unfold v in H2. rewrite (vsub_nth _ _ _ Hj) in H2.
    apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ H1 H2)). rewrite <- archimedean.Qplus. apply archimedean.Qle.
    change (rho / 4 / 2 + 8 * rho / 27 <= rho / 2)%Q.
    assert (E1 : (rho / 4 / 2 + 8 * rho / 27 == rho * Qmake 91 216)%Q) by field. assert (E2 : (rho / 2 == rho * Qmake 1 2)%Q) by field.
    rewrite E1, E2. apply Qmult_le_l; [exact Hr|unfold QArith_base.Qle; simpl; lia]. }
  rewrite (HF i Hi x Hx'). apply germ_eval_expansion. intros j Hj. unfold v. rewrite !(vsub_nth _ _ _ Hj), alg_add. apply vsub_split.
Qed.

(** If F is given by germs around each y(t_k) and each step is within the domain of the local solution,
    the solution is analytic on [t_0, t_n] *)
Theorem ode_steps_analytic {d} (F : E^d -> E^d) (t : nat -> R) n (y : R -> E^d) :
  (0 < n)%nat ->
  (forall k, (k < n)%nat -> t k <= t (S k)) ->
  (forall k, (k < n)%nat -> { rho : Q & { M : Q & ((0 < rho)%Q * (0 < M)%Q * (t (S k) - t k <= inject_Q (tmax rho M)) *
     germs_at F (y (t k)) rho M)%type } }) ->
  ode_solution F (t 0%nat) (t n) y ->
  forall i, (i < d)%nat ->
  analytic_on (J := nat) (K := R) (fun s => in_interval (t 0%nat) (t n) (s\_0)) (fun s => (y (s\_0))\_i).
Proof.
  intros N Mono G Dy. apply (ode_solution_analytic F _ _ y Dy). destruct n as [|n]; [lia|]. clear N.
  induction n as [|n IH]; intros s Is.
  - destruct (G 0%nat (Nat.lt_0_succ _)) as [rho [M [[[Hr HM] Ht] G0]]].
    apply (germs_along_solution F rho M _ _ y (t 0%nat) s Hr HM G0 Dy); [split; [apply le_refl|apply Mono; lia]|exact Is|].
    change (abs (s - t 0%nat) <= inject_Q (tmax rho M)). rewrite (abs_pos _ (sub_nonneg _ _ (proj1 Is))).
    apply (le_trans _ (t 1%nat - t 0%nat)); [apply le_plus_compat, Is|exact Ht].
  - assert (T0 : forall m, (m <= S n)%nat -> t 0%nat <= t m).
    { induction m as [|m IHm]; intros Hm; [apply le_refl|]. apply (le_trans _ (t m)); [apply IHm; lia|apply Mono; lia]. }
    pose proof (Mono (S n) (Nat.lt_succ_diag_r _)) as Tn.
    destruct (G (S n) (Nat.lt_succ_diag_r _)) as [rho [M [[[Hr HM] Ht] Gn]]]. set (T := inject_Q (tmax rho M) : R) in *.
    assert (Lt : CRlt CR (t (S n) - T) (t (S n))).
    { apply (CRle_lt_trans _ (t (S n) - T + 0)); [setoid_replace (t (S n) - T + 0) with (t (S n) - T) by ring; apply le_refl|].
      apply (CRlt_le_trans _ (t (S n) - T + T)); [apply CRplus_lt_compat_l; apply (CR_of_Q_lt CR 0), tmax_pos; assumption|].
      setoid_replace (t (S n) - T + T) with (t (S n)) by ring. apply le_refl. }
    destruct (snd (CRltLinear CR) _ s _ Lt) as [L|L].
    + apply (germs_along_solution F rho M _ _ y (t (S n)) s Hr HM Gn Dy); [split; [apply T0; lia|exact Tn]|exact Is|].
      apply abs_between; [|apply (le_trans _ (t (S (S n)) - t (S n))); [apply le_plus_compat, Is|exact Ht]].
      fold T. apply sub_le. setoid_replace (s - t (S n) - - T) with (s - (t (S n) - T)) by ring. apply sub_nonneg. exact (CRlt_asym _ _ L).
    + apply (IH (fun k Hk => Mono k (Nat.lt_lt_succ_r _ _ Hk)) (fun k Hk => G k (Nat.lt_lt_succ_r _ _ Hk))
        (solution_restrict _ _ _ _ _ _ (le_refl _) Tn Dy)). split; [apply Is|exact (CRlt_asym _ _ L)].
Qed.
End SolutionAnalytic.
