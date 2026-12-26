(*
   Correctness of the solver

   Definitions:
     analytic_on f a b == f is given by a convergent power series around every point of
         [a, b]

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

(** * Solutions are analytic *)
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

Local Abbreviation ps_sum c h := (vps_sum (NormedModule0 := scalar_module) c h).

Definition analytic_on (f : R -> E) (a b : R) : Type :=
  forall s, in_interval a b s ->
  { c : nat -> E & { M : R & { Rb : R & { rho : Q &
    prod ((0 < rho)%Q /\ (forall n, `|c n| <= M * npow Rb n) /\ (1 + 1) * (inject_Q rho * Rb) <= 1)
         (forall h, abs h <= inject_Q rho -> in_interval a b (s + h) -> vconverges_to (ps_sum c h) (f (s + h))) }}}}.

Lemma ps_sum_shift (c : nat -> E) v h N :
  ps_sum (fun n => match n with O => v + c 0%nat | S m => c (S m) end) h (S N) == (v + ps_sum c h (S N))%V.
Proof.
  unfold vps_sum. rewrite !vsum_S_fun. cbn [act_pow]. set (X := vsum _ N). rewrite <- !alg_add. ring.
Qed.

Section Run.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).

Theorem solution_analytic t0 T (Y : R -> E^(S d)) i : ode_solution (poly_field p) t0 T Y -> (i <= d)%nat ->
  analytic_on (fun t => (Y t)\_i) t0 T.
Proof.
  intros DY Hi s Is.
  set (ys := Y s). set (r := max_step d p ys (qpow 2 0)). set (Z := step_solution d p (qpow 2 0) s ys).
  assert (DZ : ode_solution (poly_field p) (s - r) (s + r) Z) by (apply poly_solution; intros k Hk; exact (step_solution_deriv d p (qpow 2 0) s ys k Hk)).
  assert (E0 : forall k, (k <= d)%nat -> tuple_nth k (Y s) 0 == tuple_nth k (Z s) 0).
  { intros k Hk. apply tuple_nth_proper; [|reflexivity]. symmetry. apply (step_solution_start). }
  assert (R0 : 0 <= r) by apply (rad_nonneg d p ys (qpow 2 0)).
  set (rho := rad_lower d p (qpow 2 0) ys).
  assert (Hrho : inject_Q rho <= r) by apply rad_lower_le.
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
  exists (`|ys\_i| + inject_Q (qpow 2 0)), (Rc d p ys (qpow 2 0)), rho. split; [split; [|split]|].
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
    rewrite (Key h Hh Ish). unfold Z, step_solution. rewrite local_solution_nth by lia.
    assert (Eh : s + h - s == h) by ring.
    rewrite (tuple_nth_proper i _ _ (sol_proper d p ys (qpow 2 0) (s + h - s) h Eh) 0 0 (reflexivity _)).
    rewrite ps_sum_shift, alg_add, vsub_vadd, vsub_diag, vadd0_l.
    rewrite <- (vsum_ps_sum d p ys). rewrite (tuple_nth_default _ i 0 vzero) by lia. apply HN. lia.
Qed.
End Run.

(** * Runs *)
Theorem run_correct {d} (p : (@mpoly E (S d))^(S d)) y0 rho h `{!forall k, QPos (rho k)} n t0 : (0 < n)%nat -> run_valid p y0 rho h n ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) t0 y0 (run_time h t0 n) y *
    (forall k, (k <= n)%nat -> y (run_time h t0 k) == exact_run p y0 rho h k) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => (y t)\_i) t0 (run_time h t0 n)) *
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
  - intros z [Z0 DZ] t It. apply (tuple_nth_ext' _ _ 0 0). intros k K.
    apply (solution_unique d p t0 _ z _ DZ DY); auto; [|lia].
    intros m Hm. rewrite Z0, Y0. reflexivity.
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
    (forall i, (i <= d)%nat -> analytic_on (fun t => (y t)\_i) (inject_Q 0) (inject_Q (time ss))) *
    (forall z, ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N. set (n := length l). assert (Ln : length ss = n) by apply length_map.
  destruct (run_exact d p Nmax wc Hwc pc Fc Hc l Hl y0 yb Hy Hrun n (le_n n)) as [V _].
  destruct (run_correct p y0 rho (step_sizes ss) n (inject_Q 0 : R) N V) as [Y [[[[Y0 DY] P] An] U]].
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
  - intros i Hi s Is. destruct (An i Hi s (conj (proj1 Is) (le_trans _ _ _ (proj2 Is) L2))) as [c [M [Rb [rho [A1 A2]]]]].
    exists c, M, Rb, rho. split; [exact A1|]. intros h0 Hh I. apply A2; auto. split; [apply I|apply (le_trans _ _ _ (proj2 I) L2)].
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
    (forall i, (i <= d)%nat -> analytic_on (fun t => (y t)\_i) (inject_Q 0) (inject_Q (time ss))) *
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
    (forall i, (i <= d)%nat -> analytic_on (fun t => (y t)\_i) (inject_Q 0) (inject_Q (time ss))) *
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
