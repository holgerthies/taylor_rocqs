(* Correctness of runs of the solver's step function.

   For the polynomial initial value problem
       y'(t) = p(y(t)),   y(t0) = y0
   a run computes points y_0, ..., y_n at times t_0, ..., t_n, where y_(k+1) is the value
   of the solver's step (pivp_solution_i of pivp.v) of size h_k = t_(k+1) - t_k from y_k.
   The state space is E^(d+1) for a complete normed algebra E; time is real.
   Theorem run_correct: there is a function y that
   - solves the initial value problem on [t_0, t_n],
   - passes through all computed points, y(t_k) = y_k,
   - is analytic on [t_0, t_n],
   - and is the only solution of the initial value problem on [t_0, t_n].
   ball_run_correct: for balls over E (ball.v), the exact trajectory along the
   steps of a successful ball run is such a run, and every successful ball run along
   these steps, at any precision, encloses the solution at the step times.
   solve_correct: the balls returned by solve (ballsolver.v) enclose the solution at the
   step times.
   trajectory_correct: the instance E = BR; the points of trajectory (ballreal.v) lie on
   the solution, with no hypotheses. *)
From Stdlib Require Import QArith List Arith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers polynomial polyivp transfer normedspace derivative.
Require Import powerseries odesolution polystep trajectory ball breal ballstep ballsolver ballreal.

Section Correct.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* the state space: a complete normed algebra E *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

(* power series sum_n h^n c_n in real time *)
Local Abbreviation ps_sum c h := (vps_sum (NormedModule0 := scalar_module) c h).

(* f is analytic on [a, b]: at every point s of [a, b] it is given by a power series
   f(s + h) = sum_n h^n c_n for |h| <= rho, with |c_n| <= M R^n and 2 rho R <= 1 *)
Definition analytic_on (f : R -> E) (a b : R) : Type :=
  forall s, in_interval a b s ->
  { c : nat -> E & { M : R & { Rb : R & { rho : Q &
    prod ((0 < rho)%Q /\ (forall n, `|c n| <= M * npow Rb n) /\ (1 + 1) * (inject_Q rho * Rb) <= 1)
         (forall h, abs h <= inject_Q rho -> in_interval a b (s + h) -> vconverges_to (ps_sum c h) (f (s + h))) }}}}.

(* the series of y0_i + sol: the constant y0_i is added to the coefficient c_0 *)
Lemma ps_sum_shift (c : nat -> E) v h N :
  ps_sum (fun n => match n with O => v + c 0%nat | S m => c (S m) end) h (S N) == vadd v (ps_sum c h (S N)).
Proof.
  unfold vps_sum. rewrite !vsum_S_fun. cbn [act_pow]. set (X := vsum _ N). rewrite <- !alg_add. ring.
Qed.

Section Run.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

(* a solution of y' = p(y) on [t0, T] is analytic: at a point s it is the series of
   the step solution starting at (s, y(s)), by uniqueness forward and backward *)
Theorem solution_analytic t0 T (Y : R -> E^(S d)) i : ode_solution (poly_field p) t0 T Y -> (i <= d)%nat ->
  analytic_on (fun t => tuple_nth i (Y t) 0) t0 T.
Proof.
  intros DY Hi s Is.
  set (ys := Y s). set (r := rad d p ys (qpow 2 0)). set (Z := step_solution d p 0 s ys).
  assert (DZ : ode_solution (poly_field p) (s - r) (s + r) Z) by (apply poly_solution; intros k Hk; exact (step_solution_deriv d p 0 s ys k Hk)).
  assert (E0 : forall k, (k <= d)%nat -> tuple_nth k (Y s) 0 == tuple_nth k (Z s) 0).
  { intros k Hk. apply tuple_nth_proper; [|reflexivity]. symmetry. apply (step_solution_start). }
  assert (R0 : 0 <= r) by apply (rad_nonneg d p ys (qpow 2 0)).
  set (rho := rad_lower d p 0 ys).
  assert (Hrho : inject_Q rho <= r) by apply rad_lower_le.
  (* the run and the step solution from (s, y(s)) agree near s *)
  assert (Key : forall h, abs h <= inject_Q rho -> in_interval t0 T (s + h) ->
                tuple_nth i (Y (s + h)) 0 == tuple_nth i (Z (s + h)) 0).
  { intros h Hh [Lo Hi1]. pose proof (abs_interval h r (le_trans _ _ _ Hh Hrho)) as [Hl Hu].
    assert (Lr : s - r <= s) by (apply sub_le; setoid_replace (s - (s - r)) with r by ring; auto).
    assert (Ur : s <= s + r) by (setoid_replace s with (s + 0) at 1 by ring; apply le_le_plus_le; [apply le_refl|auto]).
    assert (G : forall u : E, `|vsub u u| <= 0) by (intros u; rewrite vsub_diag, norm_vzero; apply le_refl).
    apply vsub_eq. apply (le_cases 0 h); intros S0.
    - assert (Sh : s <= s + h) by (setoid_replace s with (s + 0) at 1 by ring; apply le_le_plus_le; [apply le_refl|auto]).
      assert (Zh : s + h <= s + r) by (apply le_le_plus_le; [apply le_refl|auto]).
      rewrite (solution_unique d p s (s + h) Y Z
                 (solution_restrict _ _ _ _ _ _ (proj1 Is) Hi1 DY)
                 (solution_restrict _ _ _ _ _ _ Lr Zh DZ) E0 (s + h) i (conj Sh (le_refl _)) Hi).
      apply G.
    - assert (Sh : s + h <= s) by (setoid_replace s with (s + 0) at 2 by ring; apply le_le_plus_le; [apply le_refl|auto]).
      assert (Zh : s - r <= s + h) by (setoid_replace (s - r) with (s + - r) by ring; apply le_le_plus_le; [apply le_refl|auto]).
      rewrite (solution_unique_back d p (s + h) s Y Z
                 (solution_restrict _ _ _ _ _ _ Lo (proj2 Is) DY)
                 (solution_restrict _ _ _ _ _ _ Zh Ur DZ) E0 (s + h) i (conj (le_refl _) Sh) Hi).
      apply G. }
  assert (Rb0 : 0 <= Rc d p ys (qpow 2 0)) by apply (Rc_nonneg d p ys (qpow 2 0)).
  exists (fun m => match m with O => tuple_nth i ys 0 + coeff d p ys i 0 | S m => coeff d p ys i (S m) end).
  exists (`|tuple_nth i ys 0| + inject_Q (qpow 2 0)), (Rc d p ys (qpow 2 0)), rho. split; [split; [|split]|].
  - apply rad_lower_pos.
  - intros [|m].
    + cbn [npow]. rewrite mul1, alg_add. apply (le_trans _ _ _ (norm_triangle _ _)). apply le_le_plus_le; [apply le_refl|].
      pose proof (coeff_bound d p ys (qpow 2 0) i 0 ltac:(lia)) as B. cbn [npow] in B. rewrite mul1 in B. exact B.
    + apply (le_trans _ _ _ (coeff_bound d p ys (qpow 2 0) i (S m) ltac:(lia))). rewrite !(mulC _ (npow _ _)).
      apply mul_le_compat_pos; [apply npow_pos; auto|].
      assert (G2 : forall u v : R, 0 <= u -> v <= u + v).
      { intros u v U. setoid_replace v with (0 + v) at 1 by ring. apply le_le_plus_le; [auto|apply le_refl]. }
      apply G2, norm_nonneg.
  - apply (le_trans _ ((1 + 1) * (r * Rc d p ys (qpow 2 0)))); [|apply (rad_Rc d p ys (qpow 2 0))].
    apply mul_le_compat_pos; [apply (le_trans _ _ _ le_0_1); setoid_replace (1 : R) with (1 + 0 : R) at 1 by ring;
      apply le_le_plus_le; [apply le_refl|apply le_0_1]|].
    rewrite !(mulC _ (Rc d p ys (qpow 2 0))). apply mul_le_compat_pos; auto.
  - intros h Hh Ish eps He.
    destruct (sol_converges_nth d p ys (qpow 2 0) i h ltac:(lia) (abs_interval h r (le_trans _ _ _ Hh Hrho)) eps He) as [N0 HN].
    exists (S N0). intros N HN'. destruct N; [lia|].
    rewrite (Key h Hh Ish). unfold Z, step_solution. rewrite Ysol_nth by lia.
    assert (Eh : s + h - s == h) by ring.
    rewrite (tuple_nth_proper i _ _ (sol_proper d p ys (qpow 2 0) (s + h - s) h Eh) 0 0 (reflexivity _)).
    rewrite ps_sum_shift, alg_add, vsub_vadd, vsub_diag, vadd0_l.
    rewrite <- (vsum_ps_sum d p ys). rewrite (tuple_nth_default _ i 0 vzero) by lia. apply HN. lia.
Qed.
End Run.

(* a run: points pt 0, ..., pt n with rational step sizes hs k, where pt (k+1) is the
   value of the solver's step of size hs k from pt k with weight exponent ks k, and hs k
   is in its domain *)
Definition run_valid {d} (p : (@mpoly E (S d))^(S d)) (pt : nat -> E^(S d)) (hs : nat -> Q) (ks : nat -> nat) n : Prop :=
  forall k, (k < n)%nat -> Qlt 0 (hs k) /\ inject_Q (hs k) <= rad d p (pt k) (qpow 2 (ks k)) /\
    forall i, (i <= d)%nat -> tuple_nth i (Ysol d p (pt k) (qpow 2 (ks k)) (inject_Q (hs k))) 0 == tuple_nth i (pt (S k)) 0.

(* times t0, t0 + hs 0, ... of the run *)
Definition run_time (hs : nat -> Q) t0 k := run_end hs k 0 t0.

Theorem run_correct d (p : (@mpoly E (S d))^(S d)) pt hs ks n t0 : (0 < n)%nat -> run_valid p pt hs ks n ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) t0 (pt 0%nat) (run_time hs t0 n) y *
    (forall k, (k <= n)%nat -> y (run_time hs t0 k) == pt k) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) t0 (run_time hs t0 n)) *
    (forall z, ivp_solution (poly_field p) t0 (pt 0%nat) (run_time hs t0 n) z ->
       forall t, in_interval t0 (run_time hs t0 n) t -> z t == y t) }.
Proof.
  intros N V.
  assert (P1 : forall k, (k < n)%nat -> Qlt 0 (hs k)) by apply V.
  assert (P2 : forall k, (k < n)%nat -> h hs k <= rad d p (pt k) (qpow 2 (ks k))) by apply V.
  assert (P3 := fun k i K => proj2 (proj2 (V k K)) i).
  set (Y := run_curve d p pt hs ks n 0 t0).
  assert (Y0 : Y t0 == pt 0%nat) by apply (run_curve_points d p pt hs ks n P1 P2 P3 t0 0), Nat.le_0_l.
  assert (DY : ode_solution (poly_field p) t0 (run_time hs t0 n) Y)
    by exact (run_curve_deriv d p pt hs ks n P1 P2 P3 t0 N).
  exists Y. split; [split; [split; [split|]|]|].
  - exact Y0.
  - exact DY.
  - intros k K. apply (run_curve_points d p pt hs ks n P1 P2 P3 t0 k K).
  - intros i Hi. apply (solution_analytic d p _ _ Y i DY Hi).
  - intros z [Z0 DZ] t It. apply (tuple_nth_ext' _ _ 0 0). intros k K.
    apply (solution_unique d p t0 _ z _ DZ DY); auto; [|lia].
    intros m Hm. rewrite Z0, Y0. reflexivity.
Qed.
End Correct.

Lemma nth_map_seq {T} (f : nat -> T) n j x : (j < n)%nat -> nth j (map f (seq 0 n)) x = f j.
Proof. intros J. rewrite (nth_indep _ x (f 0%nat)) by (rewrite length_map, length_seq; auto). rewrite map_nth, seq_nth; auto. Qed.

Definition step_sizes (l : list Z) j : Q := Qmake 1 (Z.to_pos (Z.shiftl 1 (nth j l 0%Z))).

Lemma run_firstn {Bt} `{BallOps Bt} {d} w (pb : (@mpoly Bt (S d))^(S d)) Fb l : forall n yb,
  run w pb Fb l yb <> None -> run w pb Fb (firstn n l) yb <> None.
Proof.
  induction l as [|[N s] l IH]; intros [|n] yb R; cbn [firstn run] in *; try discriminate; auto.
  destruct (step w pb Fb N s yb); [apply IH; auto|contradiction].
Qed.

(* ball runs over a complete normed algebra E: the exact trajectory along the steps of a
   successful ball run, each with its own order and size, is a run of the solver, so it lies on the unique analytic solution
   of the initial value problem, and every successful ball run encloses that solution *)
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

(* the exact trajectory after the first n steps *)
Local Notation xr n := (exact_run d p wc pc Fc (firstn n l) y0 yb).

Lemma exact_run_valid : run_valid p (fun n => xr n) (step_sizes ss) (run_weight wc pc Fc l yb) (length l).
Proof.
  intros n J.
  destruct (exact_run_prefix d p Nmax wc Hwc pc Fc Hc l y0 yb n Hl Hy J Hrun) as [Hh Ex].
  rewrite Ex. set (y := exact_run _ _ _ _ _ (firstn n l) _ _) in *.
  split; [|split].
  - unfold Qlt. simpl. lia.
  - exact (le_trans _ _ _ (le_abs _) Hh).
  - intros i Hi. unfold next. destruct (seq_to_tuple _ _) as [t Ht]. cbn [proj1_sig].
    rewrite Ht, Ysol_nth by lia. rewrite addC. reflexivity.
Qed.

Lemma step_sizes_time zs : forall j (s : R) q, (j <= length zs)%nat -> s == inject_Q q ->
  run_time (step_sizes zs) s j == inject_Q (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q (firstn j zs) q).
Proof.
  unfold run_time. induction zs as [|x zs IH]; intros [|n] s q J Es; simpl in J; try lia; cbn [run_end firstn fold_left]; auto.
  assert (Sh : forall j k (s : R), run_end (step_sizes (x :: zs)) j (S k) s = run_end (step_sizes zs) j k s)
    by (intros j0; induction j0; intros; simpl; auto).
  rewrite Sh. apply IH; [lia|]. unfold h. rewrite Es, <- archimedean.Qplus. reflexivity.
Qed.

Theorem ball_run_correct : (0 < length l)%nat ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) y *
    (forall n, (n <= length l)%nat -> y (inject_Q (time (firstn n ss))) == xr n) *
    (forall n w pb Fb l' yw r, (0 <= w)%Z -> encl d p Nmax w pb Fb -> (n <= length l)%nat ->
       orders_ok Nmax l' -> map snd l' = firstn n ss -> trel (inbE w) y0 yw -> run w pb Fb l' yw = Some r ->
       trel (inbE w) (y (inject_Q (time (firstn n ss)))) r) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) (inject_Q 0) (inject_Q (time ss))) *
    (forall z, ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N. set (n := length l). assert (Ln : length ss = n) by apply length_map.
  destruct (run_correct d p _ (step_sizes ss) (run_weight wc pc Fc l yb) n (inject_Q 0 : R) N exact_run_valid) as [Y [[[[Y0 DY] P] An] U]].
  set (T := run_time (step_sizes ss) (inject_Q 0 : R) n) in *.
  assert (Ej : forall j, (j <= n)%nat -> run_time (step_sizes ss) (inject_Q 0 : R) j == inject_Q (time (firstn j ss))).
  { intros m J. unfold time. rewrite (injectQ_proper _ _ (Qred_correct _)). apply step_sizes_time; [lia|reflexivity]. }
  assert (ET : T == inject_Q (time ss)) by (unfold T; rewrite Ej, <- Ln, firstn_all by lia; reflexivity).
  assert (L1 : T <= inject_Q (time ss)) by (rewrite ET; apply le_refl).
  assert (L2 : inject_Q (time ss) <= T) by (rewrite ET; apply le_refl).
  assert (Ij : forall j, (j <= n)%nat -> in_interval (inject_Q 0 : R) T (run_time (step_sizes ss) (inject_Q 0 : R) j)).
  { intros m J. pose proof (fun m M => proj1 (exact_run_valid m M)) as P1. split; [apply (run_end_ge _ n P1); lia|].
    unfold T, run_time.
    replace (run_end (step_sizes ss) n 0 (inject_Q 0 : R)) with (run_end (step_sizes ss) (n - m) (0 + m) (run_end (step_sizes ss) m 0 (inject_Q 0 : R)))
      by (rewrite <- run_end_app; f_equal; lia).
    apply (run_end_ge _ n P1). lia. }
  assert (Pt : forall j, (j <= n)%nat -> Y (inject_Q (time (firstn j ss))) == xr j).
  { intros j J. apply (tuple_nth_ext' _ _ vzero vzero). intros i Hi.
    assert (Iy : in_interval (inject_Q 0 : R) T (inject_Q (time (firstn j ss)))) by (unfold in_interval; rewrite <- Ej by auto; apply Ij; auto).
    rewrite <- (deriv_proper _ _ _ _ (fst (is_derivative_components _ _ _ _) DY i Hi) _ _ (Ij j J) Iy (Ej j J)).
    apply (tuple_nth_proper i (Y (run_time (step_sizes ss) (inject_Q 0 : R) j)) (xr j)); [apply P; auto|reflexivity]. }
  exists Y. split; [split; [split; [split; [split|]|]|]|].
  - exact Y0.
  - exact (solution_restrict _ _ _ _ _ _ (le_refl _) L2 DY).
  - exact Pt.
  - intros j w pb Fb l' yw r W He J O' Es Hyw Hr i Hi a b.
    assert (Oj : orders_ok Nmax (firstn j l)) by (pose proof Hl as O; rewrite <- (firstn_skipn j l) in O; exact (proj1 (proj1 (Forall_app _ _ _) O))).
    pose proof (run_sound d p Nmax wc Hwc pc Fc Hc w W pb Fb He (firstn j l) l' y0 yb yw r Oj O'
                  ltac:(rewrite <- firstn_map; exact Es) Hy Hyw (run_firstn wc pc Fc l j yb Hrun) Hr i Hi a b) as X.
    refine (inbE_proper w _ _ _ _ X). apply tuple_nth_proper; [symmetry; apply Pt; auto|reflexivity].
  - intros i Hi s Is. destruct (An i Hi s (conj (proj1 Is) (le_trans _ _ _ (proj2 Is) L2))) as [c [M [Rb [rho [A1 A2]]]]].
    exists c, M, Rb, rho. split; [exact A1|]. intros h0 Hh I. apply A2; auto. split; [apply I|apply (le_trans _ _ _ (proj2 I) L2)].
  - intros zf [Z0 DZ] t It. apply U; [split; [exact Z0|]|split; [apply It|apply (le_trans _ _ _ (proj2 It) L2)]].
    exact (solution_restrict _ _ _ _ _ _ (le_refl _) L1 DZ).
Qed.
End BallRun.

(* the balls returned by approx_run and solve enclose the solution at the step times *)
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

(* the balls of a run at any precision w, order N and step sizes 2^-j h_max enclose the
   solution at the step times *)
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

(* the steps at fixed parameters, also if they do not reach T *)
Theorem approx_run_correct T w N j k : (0 <= w)%Z -> (N <= Nmax)%nat ->
  let l := snd (approx_run (Bt := Bt) D T w N j k nil 0%Z (ball_y0 D w)) in (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       trel (inbE (CR := CR) w) (y (inject_Q (time (map fst (firstn i l))))) (last_ball (ball_y0 D w) (firstn i l))) }.
Proof.
  intros W L. apply (is_run_correct w N); auto. exists j.
  apply approx_run_is_run; [intros i; rewrite firstn_nil; reflexivity|reflexivity].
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

(* trajectory of ballreal.v: the instance E = BR of ball_run_correct, where the point after
   j steps is the exact trajectory (z, point_spec) *)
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
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) (inject_Q 0) (inject_Q (time ss))) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N.
  destruct (ball_run_correct (CR := BRealConstructive) d (@pA d ivp) Nmax (Z.of_nat wp) (wp0 wp) _ _
              (encl_D D (Z.of_nat wp) (wp0 wp)) _ (const_order_ok _ _ _ (order_le _ _)) (start D) (ball_y0 D (Z.of_nat wp)) (y0_inb D (Z.of_nat wp) (wp0 wp))
              Hss ltac:(unfold const_order; rewrite length_map; exact N))
    as [Y [[[[S P] _] An] U]]. rewrite const_order_snd in *.
  assert (P' : forall n, (n <= length ss)%nat -> Y (inject_Q (time (firstn n ss))) == z D wp (firstn n ss)).
  { intros n Hn. unfold z, const_order. rewrite <- firstn_map. apply P. unfold const_order. rewrite length_map. exact Hn. }
  exists Y. split; [split; [split|]|]; auto.
  intros j J i Hi. unfold points. rewrite nth_map_seq by lia. cbn [fst snd].
  rewrite nth_map_seq by lia. rewrite point_spec. unfold zi.
  rewrite (tuple_nth_indep _ i (inject_Q 0 : BR) 0) by lia.
  apply (tuple_nth_proper i _ _ (P' j J)). reflexivity.
Qed.
End Steps.

(* the points of trajectory lie on the solution of the initial value problem,
   which is analytic and unique *)
Theorem trajectory_correct T k wmax : let ss := snd (choose_steps D T k wmax) in (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (trajectory D T k wmax) (0%Q, nil))))) 0 == nth i (snd (nth n (trajectory D T k wmax) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) (inject_Q 0) (inject_Q (time ss))) *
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
