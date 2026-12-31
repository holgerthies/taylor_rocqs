(*
   Correctness of the solver

   Main results:
     solution_analytic : solutions of polynomial ODEs are analytic
     run_correct : there is a unique solution of the initial value problem through all
         points of a run, and it is analytic
     ball_run_solution : for a successful run on balls such a solution exists
     ball_run_correct : and the balls computed by the run enclose it
     approx_run_correct, solve_correct : the balls returned by approx_run and solve
         enclose the solution at the times of the steps
     trajectory_correct : the points of trajectory (real_solver.v) lie on the solution
     endpoint_at_correct : and so does the point of endpoint_at
*)
From Stdlib Require Import QArith Qminmax List Arith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers mpolynomial polyivp coefficients transfer normedspace derivative.
Require Import powerseries odesolution polyode multiindex germeval polygerm germcomp germode polystep trajectory ball ballreals ballstep ballsolver real_solver.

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
  intros DY Hi. apply (ode_solution_analytic (poly_field p) a b Y DY); [|lia]. intros s _ j Hj.
  destruct (poly_analytic d (p\_j) (fun _ => True) (Y s) I) as [g Eg]. exists g. intros x Hx.
  rewrite poly_field_nth by exact Hj. apply Eg. exact I.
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

Section Solution.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)).
Variables (wc : Z) (Hwc : (0 <= wc)%Z) (pc : (@mpoly Bt (S d))^(S d)) (Fc : nat -> Bt^(S d) -> list (list Bt)).
Variables (Hc : encl d p wc pc Fc) (l : list (nat * Z)).
Variables (y0 : E^(S d)) (yb : Bt^(S d)) (Hy : y0 ∈[wc] yb) (Hrun : run wc pc Fc l yb <> None).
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

Theorem ball_run_solution : (0 < length l)%nat ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) y *
    (forall n, (n <= length l)%nat -> y (inject_Q (time (firstn n ss))) == yr n) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (fun t => in_interval (inject_Q 0) (inject_Q (time ss)) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field p) (inject_Q 0) y0 (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N. set (n := length l). assert (Ln : length ss = n) by apply length_map.
  destruct (run_exact d p wc Hwc pc Fc Hc l y0 yb Hy Hrun n (le_n n)) as [V _].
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
  exists Y. split; [split; [split; [split|]|]|].
  - exact Y0.
  - exact (solution_restrict _ _ _ _ _ _ (le_refl _) L2 DY).
  - exact Pt.
  - intros i Hi. apply (solution_analytic d p _ _ Y i (solution_restrict _ _ _ _ _ _ (le_refl _) L2 DY) Hi).
  - intros zf [Z0 DZ] t It. apply U; [split; [exact Z0|]|split; [apply It|apply (le_trans _ _ _ (proj2 It) L2)]].
    exact (solution_restrict _ _ _ _ _ _ (le_refl _) L1 DZ).
Qed.
End Solution.

(* if the run with the steps l from the balls a0 succeeds, then for every y0 in a0 there is a
   unique solution on [0, T], and at the time t k of the k-th step it is in the k-th balls *)
Theorem ball_run_correct d (p : (@mpoly E (S d))^(S d)) w pb Fb l (y0 : E^(S d)) (a0 : Bt^(S d)) :
  (0 <= w)%Z -> encl d p w pb Fb -> (0 < length l)%nat ->
  y0 ∈[w] a0 -> run w pb Fb l a0 <> None ->
  let t k := (inject_Q (time (firstn k (map snd l))) : R) in
  let T := (inject_Q (time (map snd l)) : R) in
  { y : R -> E^(S d) &
    ivp_solution (poly_field p) (inject_Q 0) y0 T y *
    (forall k a, (k <= length l)%nat -> run w pb Fb (firstn k l) a0 = Some a -> y (t k) ∈[w] a) *
    (forall z, ivp_solution (poly_field p) (inject_Q 0) y0 T z -> forall s, in_interval (inject_Q 0) T s -> z s == y s) }.
Proof.
  intros W He L Hy Hr t T.
  destruct (ball_run_solution d p w W pb Fb He l y0 a0 Hy Hr L) as [y [[[Sy P] _] U]].
  exists y. split; [split; [exact Sy|]|exact U]. intros k a K Ra i Hi u v.
  destruct (run_exact d p w W pb Fb He l y0 a0 Hy Hr k K) as [_ [b [Rb Ib]]].
  rewrite Ra in Rb. injection Rb as <-.
  refine (inbE_proper w _ _ _ _ (Ib i Hi u v)). apply tuple_nth_proper; [symmetry; apply P, K|reflexivity].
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
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} (D : ivp_data (E := E) ivp).

Lemma is_run_correct w N l : (0 <= w)%Z -> (exists j, is_run (Bt := Bt) D w N j l) -> (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       y (inject_Q (time (map fst (firstn i l)))) ∈[w] last_ball (ball_y0 D w) (firstn i l)) }.
Proof.
  intros W R N0.
  assert (Ri : forall i, run w (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) (const_order N (map fst (firstn i l))) (ball_y0 D w)
     = Some (last_ball (ball_y0 D w) (firstn i l))) by (destruct R as [j R]; intros i; apply (srun_run w N j), R).
  pose proof (Ri (length l)) as Ra. rewrite firstn_all in Ra.
  destruct (ball_run_correct (CR := CR) d (pE (E := E) d ivp.(ivp_rhs)) w _ _ (const_order N (map fst l)) (start D) (ball_y0 D w)
              W (encl_D w W) ltac:(unfold const_order; rewrite !length_map; exact N0) (y0_inb D w W)
              ltac:(rewrite Ra; discriminate)) as [Y [[S B] _]]. rewrite const_order_snd in *.
  exists Y. split; [exact S|]. intros i J. rewrite <- firstn_map.
  apply B; [unfold const_order; rewrite !length_map; exact J|].
  unfold const_order. rewrite !firstn_map. apply Ri.
Qed.

Theorem approx_run_correct T w N j k : (0 <= w)%Z ->
  let l := snd (approx_run (Bt := Bt) (ivp := ivp) T w N j k nil 0%Z (ball_y0 D w)) in (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       y (inject_Q (time (map fst (firstn i l)))) ∈[w] last_ball (ball_y0 D w) (firstn i l)) }.
Proof.
  intros W. apply (is_run_correct w N); auto. exists j.
  apply approx_run_is_run; [intros i; rewrite firstn_nil; reflexivity|reflexivity].
Qed.

Theorem solve_correct T Nmax k wmax : let (w, l) := solve (Bt := Bt) D T Nmax k wmax in (0 < length l)%nat ->
  { y : CRcarrier CR -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (time (map fst l))) y *
    (forall i, (i <= length l)%nat ->
       y (inject_Q (time (map fst (firstn i l)))) ∈[w] last_ball (ball_y0 D w) (firstn i l)) }.
Proof.
  pose proof (solve_run (Bt := Bt) D T Nmax k wmax) as R. destruct solve as [w l]. destruct R as [W R].
  exact (is_run_correct w (order Nmax w) l W R).
Qed.
End Solve.

(** * Trajectories of the real solver *)
Section BallTrajectory.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.
Context {d : nat} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp).

Section Steps.
Variables (Nmax wp : nat) (ss : list Z)
  (Hss : run (Z.of_nat wp) (ball_rhs (Z.of_nat wp) d ivp.(ivp_rhs)) (ball_coeffs (Z.of_nat wp) d ivp.(ivp_rhs)) (const_order (order Nmax (Z.of_nat wp)) ss) (ball_y0 (Bt := Bt) D (Z.of_nat wp)) <> None).

Lemma points_correct : (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (points (Bt := Bt) D Nmax wp ss) (0%Q, nil))))) 0 == nth i (snd (nth n (points (Bt := Bt) D Nmax wp ss) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (NormedModule0 := scalar_module (CR := BRealConstructive)) (fun t => in_interval (inject_Q 0) (inject_Q (time ss)) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N.
  destruct (ball_run_solution (CR := BRealConstructive) d (@pA d ivp) (Z.of_nat wp) (wp0 wp) _ _
              (encl_D (Z.of_nat wp) (wp0 wp)) _ (start D) (ball_y0 (Bt := Bt) D (Z.of_nat wp)) (y0_inb (Bt := Bt) D (Z.of_nat wp) (wp0 wp))
              Hss ltac:(unfold const_order; rewrite length_map; exact N))
    as [Y [[[S P] An] U]]. rewrite const_order_snd in *.
  assert (P' : forall n, (n <= length ss)%nat -> Y (inject_Q (time (firstn n ss))) == z (Bt := Bt) D Nmax wp (firstn n ss)).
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

Theorem trajectory_correct T Nmax k wmax : let ss := snd (choose_steps (Bt := Bt) D T Nmax k wmax) in (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (trajectory (Bt := Bt) D T Nmax k wmax) (0%Q, nil))))) 0 == nth i (snd (nth n (trajectory (Bt := Bt) D T Nmax k wmax) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (J := nat) (NormedModule0 := scalar_module (CR := BRealConstructive)) (fun t => in_interval (inject_Q 0) (inject_Q (time ss)) (t\_0)) (fun t => (y (t\_0))\_i)) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  cbv zeta. unfold trajectory. pose proof (choose_steps_run (Bt := Bt) D T Nmax k wmax) as G.
  destruct (choose_steps (Bt := Bt) D T Nmax k wmax) as [w ss]. cbn [fst snd] in *. destruct G as [W G].
  apply points_correct. rewrite ZArith.Znat.Z2Nat.id by exact W.
  destruct G as [j G]. destruct (srun (Bt := Bt) (ivp := ivp) w (order Nmax w) j ss (ball_y0 (Bt := Bt) D w)) as [r|] eqn:E; [|congruence].
  rewrite (srun_run w (order Nmax w) j ss _ r E). discriminate.
Qed.

Theorem endpoint_at_correct T Nmax k wmax : let '(t, l) := endpoint_at (Bt := Bt) D T Nmax k wmax in (0 < t)%Q ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (start D) (inject_Q t) y *
    (forall i, (i <= d)%nat -> tuple_nth i (y (inject_Q t)) 0 == nth i l czero) }.
Proof.
  unfold endpoint_at. pose proof (choose_steps_run (Bt := Bt) D T Nmax k wmax) as G.
  destruct (choose_steps (Bt := Bt) D T Nmax k wmax) as [w ss]. cbn [fst snd] in G. destruct G as [W G].
  set (ss' := match brun (Bt := Bt) D w (order Nmax w) (steps_to T (Z.to_nat w) ss) with Some _ => _ | None => ss end).
  assert (Hss : brun (Bt := Bt) D (Z.of_nat (Z.to_nat w)) (order Nmax (Z.of_nat (Z.to_nat w))) ss' <> None).
  { destruct G as [j G]. rewrite ZArith.Znat.Z2Nat.id by exact W. unfold ss'. destruct (brun (Bt := Bt) D w _ (steps_to _ _ _)) eqn:E; [congruence|].
    destruct (srun (Bt := Bt) (ivp := ivp) w (order Nmax w) j ss (ball_y0 (Bt := Bt) D w)) as [r|] eqn:F; [|congruence].
    unfold brun. rewrite (srun_run w (order Nmax w) j ss _ r F). discriminate. }
  clearbody ss'. intros T0.
  assert (L : (0 < length ss')%nat) by (destruct ss'; [discriminate T0|cbn; lia]).
  destruct (points_correct Nmax (Z.to_nat w) ss' Hss L) as [y [[[Sy P] _] _]].
  exists y. split; [exact Sy|]. intros i Hi. specialize (P (length ss') (le_n _) i Hi).
  unfold points in P. rewrite nth_map_seq in P by lia. cbn [fst snd] in P. rewrite firstn_all in P. exact P.
Qed.
End BallTrajectory.
