(*
   Correctness of the solver

   Main results:
     solution_analytic : solutions of polynomial ODEs are analytic
     run_correct : there is a unique solution of the initial value problem through all
         points of a run, and it is analytic
     ball_run_correct : for a successful run on balls such a solution exists, and every
         successful run with the same steps, at any precision, encloses it
     approx_run_correct, solve_correct : the balls returned by approx_run and solve
         enclose the solution at the times of the steps
     trajectory_correct : the points of trajectory (ballreal.v) lie on the solution
*)
From Stdlib Require Import QArith Qminmax List Arith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers polynomial polyivp transfer normedspace derivative.
Require Import powerseries odesolution multiindex germ germcomp germode polystep trajectory ball breal ballstep ballsolver ballreal.

Section Correct.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(** * Solutions are analytic *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

Section Run.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

Theorem solution_analytic a b (Y : R -> E^(S d)) i : ode_solution (poly_field p) a b Y -> (i <= d)%nat ->
  analytic_on (J := nat) (K := R) (fun t => in_interval a b (t\_0)) (fun t => (Y (t\_0))\_i).
Proof.
  intros DY Hi c Ic. set (s := c\_0) in *. set (ys := Y s). set (rho := qpow 2 0).
  assert (Hi' : (i < S d)%nat) by lia.
  set (M := rhs_boundQ d p ys rho). set (M0 := rhs_boundQ_pos d p ys rho : (0 < M)%Q).
  set (g1 := germ_const (E := E) (rad_t rho M) (rad_t_pos rho M (qpos (q := rho)) M0) (ys\_i)).
  set (g2 := ygerm (rhs_series d p ys) rho M (qpos (q := rho)) M0 (rhs_series_l1 d p ys rho) i Hi').
  exists (germ_add g1 g2). intros x Hx Ix. set (h := x\_0 - s).
  (* the local solution at ys solves the equation on [s - tmax, s + tmax] *)
  set (Tm := inject_Q (tmax rho M) : R).
  assert (DZ : ode_solution (poly_field p) (s - Tm) (s + Tm) (step_solution d p rho s ys)).
  { assert (D : ode_solution (poly_field p) (- Tm) Tm (local_solution d p ys rho)).
    { refine (is_derivative_on_mono _ _ _ _ _ (local_solution_ode_ball (Time := R) d p ys rho (sol d p ys rho) (sol_germ d p ys rho))).
      intros t [T0 T1]. apply abs_between; assumption. }
    exact (is_derivative_shift _ _ s _ D). }
  assert (Hh : `|h| <= Tm).
  { specialize (Hx 0%nat ltac:(cbn; lia)). rewrite vsub_nth in Hx by (cbn; lia). apply (le_trans _ _ _ Hx), archimedean.Qle.
    cbn [germ_add germ_radius g1 g2 germ_const ygerm]. unfold tmax, Qdiv. apply Qmult_le_compat_r; [apply Q.le_min_l|discriminate]. }
  assert (E0 : Y s == step_solution d p rho s ys s) by (symmetry; apply step_solution_start).
  assert (T0 : 0 <= Tm) by (apply (le_trans _ _ _ (norm_nonneg h) Hh)).
  destruct (abs_interval h Tm Hh) as [Hl Hu].
  assert (Lo : s - Tm <= x\_0).
  { apply sub_le. setoid_replace (x\_0 - (s - Tm)) with (h - - Tm) by (unfold h; ring). apply sub_nonneg, Hl. }
  assert (Up : x\_0 <= s + Tm).
  { apply sub_le. setoid_replace (s + Tm - x\_0) with (Tm - h) by (unfold h; ring). apply sub_nonneg, Hu. }
  assert (Ls : s - Tm <= s) by (apply sub_le; setoid_replace (s - (s - Tm)) with Tm by ring; exact T0).
  assert (Us : s <= s + Tm) by (apply sub_le; setoid_replace (s + Tm - s) with Tm by ring; exact T0).
  assert (Key : Y (x\_0) == step_solution d p rho s ys (x\_0)).
  { apply vsub_eq. apply (le_cases s (x\_0)); intros S0.
    - rewrite (solution_unique d p s (x\_0) Y _ s (solution_restrict _ _ _ _ _ _ (proj1 Ic) (proj2 Ix) DY)
        (solution_restrict _ _ _ _ _ _ Ls Up DZ) (conj (le_refl _) S0) E0 (x\_0) (conj S0 (le_refl _))).
      rewrite vsub_diag, norm_vzero. apply le_refl.
    - rewrite (solution_unique d p (x\_0) s Y _ s (solution_restrict _ _ _ _ _ _ (proj1 Ix) (proj2 Ic) DY)
        (solution_restrict _ _ _ _ _ _ Lo Us DZ) (conj S0 (le_refl _)) E0 (x\_0) (conj (le_refl _) S0)).
      rewrite vsub_diag, norm_vzero. apply le_refl. }
  pose proof (in_half_radius_time (K := R) g1 h Hh) as H1. pose proof (in_half_radius_time (K := R) g2 h Hh) as H2.
  rewrite (germ_eval_ext _ (germ_add g1 g2) _ (time_point h) Hx (coords_le_min _ _ _ H1 H2)); [|reflexivity|].
  - rewrite (germ_eval_add g1 g2 _ H1 H2). unfold g1 at 1. rewrite germ_const_eval.
    assert (Sb : tuple_nth i (sol d p ys rho h) 0%V == germ_eval g2 (time_point h) H2) by exact (sol_germ d p ys rho h Hh i Hi' H2).
    rewrite <- Sb.
    rewrite Key. unfold step_solution. rewrite local_solution_nth, alg_add by exact Hi'. fold h.
    apply vadd_proper; [reflexivity|]. apply tuple_nth_ext2; [reflexivity|exact Hi'].
  - intros k Hk. cbn in Hk. assert (k = 0%nat) as -> by lia. rewrite vsub_nth by (cbn; lia). reflexivity.
Qed.
End Run.

(** * Runs *)
Theorem run_correct {d} (p : (@mpoly E (S d))^(S d)) y0 rho h `{!forall k, QPos (rho k)} n t0 : (0 < n)%nat -> run_valid p y0 rho h n ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) t0 y0 (run_time h t0 n) y *
    (forall k, (k <= n)%nat -> y (run_time h t0 k) == exact_run p y0 rho h k) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (fun t => in_interval t0 (run_time h t0 n) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field p) t0 y0 (run_time h t0 n) z ->
       forall t, in_interval t0 (run_time h t0 n) t -> z t == y t) }.
Proof.
  intros N V. destruct (run_solution p y0 rho h n t0 N V) as [Y [DY PY]].
  assert (Y0 : Y t0 == y0) by exact (PY 0%nat (Nat.le_0_l n)).
  exists Y. split; [split; [split; [split|]|]|].
  - exact Y0.
  - exact DY.
  - exact PY.
  - intros i Hi. apply (solution_analytic d p _ _ Y i DY Hi).
  - intros z [Z0 DZ] t It.
    apply (solution_unique d p t0 _ z _ t0 DZ DY); auto; [|rewrite Z0, Y0; reflexivity].
    split; [apply le_refl|apply (le_trans _ _ _ (proj1 It) (proj2 It))].
Qed.
End Correct.

Lemma nth_map_seq {T} (f : nat -> T) n j x : (j < n)%nat -> nth j (map f (seq 0 n)) x = f j.
Proof. intros J. rewrite (nth_indep _ x (f 0%nat)) by (rewrite length_map, length_seq; auto). rewrite map_nth, seq_nth; auto. Qed.

(** * Runs on balls *)
Section BallRun.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
#[local] Existing Instance bt_setoid.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (Nmax : nat).
Variables (wc : Z) (Hwc : (0 <= wc)%Z) (pc : (@mpoly Bt (S d))^(S d)) (Fc : (list (@mpoly Bt (S d)))^(S d)).
Variables (Hc : encl d p Nmax wc pc Fc) (l : list (nat * Z)) (Hl : orders_ok Nmax l).
Variables (y0 : E^(S d)) (yb : Bt^(S d)) (Hy : trel (inbE wc) y0 yb) (Hrun : run wc pc Fc l yb <> None).
Local Notation ss := (map snd l).

(* the exact run with the steps of the run on balls at precision wc *)
Local Notation rho := (fun k => qpow 2 (run_weight wc pc Fc l yb k)).
Local Notation yr := (exact_run p y0 rho (step_sizes ss)).

Lemma step_sizes_time zs j : (j <= length zs)%nat ->
  run_time (step_sizes zs) (inject_Q 0 : R) j == inject_Q (time (firstn j zs)).
Proof.
  unfold time. rewrite (injectQ_proper _ _ (Qred_correct _)). induction j as [|j IH]; intros J; [reflexivity|].
  rewrite (firstn_S zs 0%Z), fold_left_app by lia. cbn [run_time fold_left]. rewrite IH, <- archimedean.Qplus by lia. reflexivity.
Qed.

Theorem ball_run_correct : (0 < length l)%nat ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) y *
    (forall n, (n <= length l)%nat -> y (inject_Q (time (firstn n ss))) == yr n) *
    (forall n w pb Fb l' yw r, (0 <= w)%Z -> encl d p Nmax w pb Fb -> (n <= length l)%nat ->
       orders_ok Nmax l' -> map snd l' = firstn n ss -> trel (inbE w) y0 yw -> run w pb Fb l' yw = Some r ->
       trel (inbE w) (y (inject_Q (time (firstn n ss)))) r) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (fun t => in_interval (inject_Q 0) (inject_Q (time ss)) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N. set (n := length l). assert (Ln : length ss = n) by apply length_map.
  destruct (run_exact d p Nmax wc Hwc pc Fc Hc l Hl y0 yb Hy Hrun n (le_n n)) as [V _].
  destruct (run_correct p y0 rho (step_sizes ss) n (inject_Q 0 : R) N V) as [Y [[[[Y0 DY] P] _] U]].
  set (T := run_time (step_sizes ss) (inject_Q 0 : R) n) in *.
  assert (Ej : forall j, (j <= n)%nat -> run_time (step_sizes ss) (inject_Q 0 : R) j == inject_Q (time (firstn j ss)))
    by (intros j J; apply step_sizes_time; lia).
  assert (ET : T == inject_Q (time ss)) by (unfold T; rewrite Ej, <- Ln, firstn_all by lia; reflexivity).
  assert (L1 : T <= inject_Q (time ss)) by (rewrite ET; apply le_refl).
  assert (L2 : inject_Q (time ss) <= T) by (rewrite ET; apply le_refl).
  assert (Ij : forall j, (j <= n)%nat -> in_interval (inject_Q 0 : R) T (run_time (step_sizes ss) (inject_Q 0 : R) j))
    by (intros j J; split; [apply (run_time_le p y0 rho _ n _ V j J 0%nat); lia|apply (run_time_le p y0 rho _ n _ V n (le_n n) j J)]).
  assert (Pt : forall j, (j <= n)%nat -> Y (inject_Q (time (firstn j ss))) == yr j).
  { intros j J. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    assert (Iy : in_interval (inject_Q 0 : R) T (inject_Q (time (firstn j ss)))) by (unfold in_interval; rewrite <- Ej by auto; apply Ij; auto).
    rewrite <- (deriv_proper _ _ _ _ (fst (is_derivative_components _ _ _ _) DY i Hi) _ _ (Ij j J) Iy (Ej j J)).
    apply (tuple_nth_proper i _ _ (P j J)). reflexivity. }
  exists Y. split; [split; [split; [split; [split|]|]|]|].
  - exact Y0.
  - exact (solution_restrict _ _ _ _ _ _ (le_refl _) L2 DY).
  - exact Pt.
  - intros j w pb Fb l' yw r W He J O' Es Hyw Hr i Hi a b.
    pose proof (run_sound d p Nmax wc Hwc pc Fc Hc l Hl y0 yb Hy Hrun w W pb Fb He yw Hyw j J l' r O' Es Hr i Hi a b) as X.
    refine (inbE_proper w _ _ _ _ X). apply tuple_nth_proper; [symmetry; apply Pt; auto|reflexivity].
  - intros i Hi. apply (solution_analytic d p _ _ Y i (solution_restrict _ _ _ _ _ _ (le_refl _) L2 DY) Hi).
  - intros zf [Z0 DZ] t It. apply U; [split; [exact Z0|]|split; [apply It|apply (le_trans _ _ _ (proj2 It) L2)]].
    exact (solution_restrict _ _ _ _ _ _ (le_refl _) L1 DZ).
Qed.
End BallRun.

Section Solve.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BA : !BallApprox E Bt} `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

Lemma is_run_correct w N l : (0 <= w)%Z -> (N <= Nmax)%nat -> (exists j, is_run (Bt := Bt) D w N j l) -> (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       trel (inbE (CR := CR) w) (y (inject_Q (time (map fst (firstn i l))))) (last_ball (ball_y0 D w) (firstn i l))) }.
Proof.
  intros W L R N0.
  assert (Ri : forall i, run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) (const_order N (map fst (firstn i l))) (ball_y0 D w)
     = Some (last_ball (ball_y0 D w) (firstn i l))) by (destruct R as [j R]; intros i; apply (srun_run D w N j), R).
  pose proof (Ri (length l)) as Ra. rewrite firstn_all in Ra.
  destruct (ball_run_correct (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) Nmax w W _ _
              (encl_D D w W) (const_order N (map fst l)) (const_order_ok _ _ _ L) (start D) (ball_y0 D w) (y0_inb D w W)
              ltac:(rewrite Ra; discriminate) ltac:(unfold const_order; rewrite !length_map; exact N0))
    as [Y [[[[S P] B] An] U]]. rewrite const_order_snd in *.
  exists Y. split; [exact S|]. intros i J. rewrite <- firstn_map.
  apply (B i w _ _ (const_order N (firstn i (map fst l))) (ball_y0 D w) _ W (encl_D D w W)
           ltac:(unfold const_order; rewrite !length_map; exact J) (const_order_ok _ _ _ L) (const_order_snd _ _) (y0_inb D w W)).
  rewrite firstn_map. apply Ri.
Qed.

Theorem approx_run_correct T w N j k : (0 <= w)%Z -> (N <= Nmax)%nat ->
  let l := snd (approx_run (Bt := Bt) D T w N j k nil 0%Z (ball_y0 D w)) in (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       trel (inbE (CR := CR) w) (y (inject_Q (time (map fst (firstn i l))))) (last_ball (ball_y0 D w) (firstn i l))) }.
Proof.
  intros W L. apply (is_run_correct w N); auto. exists j.
  apply approx_run_is_run; [exact L|intros i; rewrite firstn_nil; reflexivity|reflexivity].
Qed.

Theorem solve_correct T k wmax : let (w, l) := solve (Bt := Bt) D T k wmax in (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       trel (inbE (CR := CR) w) (y (inject_Q (time (map fst (firstn i l))))) (last_ball (ball_y0 D w) (firstn i l))) }.
Proof.
  pose proof (solve_run (Bt := Bt) D T k wmax) as R. destruct solve as [w l]. destruct R as [W R].
  exact (is_run_correct w (order Nmax w) l W (order_le _ _) R).
Qed.
End Solve.

(** * Trajectories of the real solver *)
Section BallTrajectory.
Context {d : nat} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax).

Section Steps.
Variables (wp : nat) (ss : list Z)
  (Hss : run (Z.of_nat wp) (ball_rhs (Z.of_nat wp) d ivp.(ivp_rhs)) (ball_Fis (Z.of_nat wp) d (Fis_at D Nmax)) (const_order (order Nmax (Z.of_nat wp)) ss) (ball_y0 D (Z.of_nat wp)) <> None).

Lemma points_correct : (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (points D wp ss) (0%Q, nil))))) 0 == nth i (snd (nth n (points D wp ss) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (NormedModule0 := scalar_module (CR := BRealConstructive)) (fun t => in_interval (inject_Q 0) (inject_Q (time ss)) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N.
  destruct (ball_run_correct (CR := BRealConstructive) d (@pA d ivp) Nmax (Z.of_nat wp) (wp0 wp) _ _
              (encl_D D (Z.of_nat wp) (wp0 wp)) _ (const_order_ok _ _ _ (order_le _ _)) (start D) (ball_y0 D (Z.of_nat wp)) (y0_inb D (Z.of_nat wp) (wp0 wp))
              Hss ltac:(unfold const_order; rewrite length_map; exact N))
    as [Y [[[[S P] _] An] U]]. rewrite const_order_snd in *.
  assert (P' : forall n, (n <= length ss)%nat -> Y (inject_Q (time (firstn n ss))) == z D wp (firstn n ss)).
  { intros n Hn. rewrite P by (unfold const_order; rewrite length_map; exact Hn).
    unfold z. rewrite (firstn_length_le _ Hn). erewrite exact_run_ext; [reflexivity|].
    intros k K. split.
    - unfold run_weight, const_order. rewrite <- firstn_map, firstn_firstn, Nat.min_l by lia. reflexivity.
    - unfold step_sizes. rewrite nth_firstn. destruct (Nat.ltb_spec k n); [reflexivity|lia]. }
  exists Y. split; [split; [split|]|]; auto.
  intros j J i Hi. unfold points. rewrite nth_map_seq by lia. cbn [fst snd].
  rewrite nth_map_seq by lia. rewrite point_spec. unfold zi.
  rewrite (tuple_nth_indep _ i (inject_Q 0 : BR) 0) by lia.
  apply (tuple_nth_proper i _ _ (P' j J)). reflexivity.
Qed.
End Steps.

Theorem trajectory_correct T k wmax : let ss := snd (choose_steps D T k wmax) in (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (trajectory D T k wmax) (0%Q, nil))))) 0 == nth i (snd (nth n (trajectory D T k wmax) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (NormedModule0 := scalar_module (CR := BRealConstructive)) (fun t => in_interval (inject_Q 0) (inject_Q (time ss)) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  cbv zeta. unfold trajectory. pose proof (choose_steps_run D T k wmax) as G.
  destruct (choose_steps D T k wmax) as [w ss]. cbn [fst snd] in *. destruct G as [W G].
  apply points_correct. rewrite ZArith.Znat.Z2Nat.id by exact W.
  destruct G as [j G]. destruct (srun D w (order Nmax w) j ss (ball_y0 D w)) as [r|] eqn:E; [|congruence].
  rewrite (srun_run D w (order Nmax w) j ss _ r E). discriminate.
Qed.
End BallTrajectory.
