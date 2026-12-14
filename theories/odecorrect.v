(* Correctness of runs of the solver's step function.

   For the polynomial initial value problem
       y'(t) = p(y(t)),   y(t0) = y0
   a run computes points y_0, ..., y_n at times t_0, ..., t_n, where y_(k+1) is the value
   of the solver's step (pivp_solution_i of pivp.v) of size h_k = t_(k+1) - t_k from y_k.
   Theorem run_correct: there is a function y that
   - solves the initial value problem on [t_0, t_n],
   - passes through all computed points, y(t_k) = y_k,
   - is analytic on [t_0, t_n],
   - and is the only solution of the initial value problem on [t_0, t_n].
   trajectory_correct: the points of trajectory (ballreal.v) are
   such a run, so the same holds for them, with no hypotheses. *)
From Stdlib Require Import QArith List Arith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial polyivp coqreals.
Require Import derivative odesolution psderivative odederivative taylorcoefficients trajectory gluing uniqueness.
Require Import transfer ballstep breal brealcr ballreal.

Section Correct.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

(* f is analytic on [a, b]: at every point s of [a, b] it is given by a power series
   f(s + h) = sum_n c_n h^n for |h| <= rho, with |c_n| <= M R^n and 2 rho R <= 1 *)
Definition analytic_on (f : R -> R) (a b : R) : Type :=
  forall s, in_interval a b s ->
  { c : nat -> R & { M : R & { Rb : R & { rho : Q &
    prod ((0 < rho)%Q /\ (forall n, abs (c n) <= M * npow Rb n) /\ (1 + 1) * (inject_Q rho * Rb) <= 1)
         (forall h, abs h <= inject_Q rho -> in_interval a b (s + h) -> converges_to (ps_sum c h) (f (s + h))) }}}}.

Lemma le_abs x : x <= abs x.
Proof.
  apply (le_cases 0 x); intros X.
  - rewrite abs_pos; auto. apply le_refl.
  - apply (le_trans _ _ _ X). apply abs_nonneg.
Qed.

Lemma abs_interval h r : abs h <= r -> in_interval (- r) r h.
Proof.
  intros Hh. split.
  - setoid_replace h with (- - h) by ring. apply le_opp.
    apply (le_trans _ _ _ (le_abs (- h))). rewrite abs_opp. auto.
  - apply (le_trans _ _ _ (le_abs h) Hh).
Qed.

(* the series of y0_i + sol: the constant y0_i is added to the coefficient c_0 *)
Lemma ps_sum_shift c v h N :
  ps_sum (fun n => match n with O => v + c 0%nat | S m => c (S m) end) h (S N) == v + ps_sum c h (S N).
Proof.
  unfold ps_sum. rewrite !sum_S_fun. cbn [npow].
  assert (G : forall u w x : R, (u + w) * 1 + x == u + (w * 1 + x)) by (intros; ring). apply G.
Qed.

Section Run.
Variables (d : nat) (p : (@mpoly R (S d))^(S d)).

(* a solution of y' = p(y) on [t0, T] is analytic: at a point s it is the series of
   the step solution starting at (s, y(s)), by uniqueness forward and backward *)
Theorem solution_analytic t0 T (Y : R -> R^(S d)) i : ode_solution (poly_field p) t0 T Y -> (i <= d)%nat ->
  analytic_on (fun t => tuple_nth i (Y t) 0) t0 T.
Proof.
  intros DY Hi s Is.
  set (ys := Y s). set (r := rad d p ys 0). set (Z := step_solution d p 0 s ys).
  assert (DZ : ode_solution (poly_field p) (s - r) (s + r) Z) by (apply poly_solution; intros k Hk; exact (step_solution_deriv d p 0 s ys k Hk)).
  assert (E0 : forall k, (k <= d)%nat -> tuple_nth k (Y s) 0 == tuple_nth k (Z s) 0).
  { intros k Hk. apply tuple_nth_proper; [|reflexivity]. symmetry. apply (step_solution_start). }
  assert (R0 : 0 <= r) by apply rad_nonneg.
  set (rho := rad_lower d p 0 ys).
  assert (Hrho : inject_Q rho <= r) by apply rad_lower_le.
  (* the run and the step solution from (s, y(s)) agree near s *)
  assert (Key : forall h, abs h <= inject_Q rho -> in_interval t0 T (s + h) ->
                tuple_nth i (Y (s + h)) 0 == tuple_nth i (Z (s + h)) 0).
  { intros h Hh [Lo Hi1]. pose proof (abs_interval h r (le_trans _ _ _ Hh Hrho)) as [Hl Hu].
    assert (Lr : s - r <= s) by (apply sub_le; setoid_replace (s - (s - r)) with r by ring; auto).
    assert (Ur : s <= s + r) by (setoid_replace s with (s + 0) at 1 by ring; apply le_le_plus_le; [apply le_refl|auto]).
    assert (G : forall u : R, abs (u - u) <= 0).
    { intros u. setoid_replace (u - u) with (0 : R) by ring. rewrite (proj2 (abs_zero 0)) by reflexivity. apply le_refl. }
    apply sub0_eq, abs_le0. apply (le_cases 0 h); intros S0.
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
  assert (Rb0 : 0 <= Rc d p ys 0) by apply Rc_nonneg.
  exists (fun m => match m with O => tuple_nth i ys 0 + coeff d p ys i 0 | S m => coeff d p ys i (S m) end).
  exists (abs (tuple_nth i ys 0) + Kb 0), (Rc d p ys 0), rho. split; [split; [|split]|].
  - apply rad_lower_pos.
  - intros [|m].
    + cbn [npow]. rewrite mul1. apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; [apply le_refl|].
      pose proof (coeff_bound d p ys 0 i 0) as B. cbn [npow] in B. rewrite mul1 in B. exact B.
    + apply (le_trans _ _ _ (coeff_bound d p ys 0 i (S m))). rewrite !(mulC _ (npow _ _)).
      apply mul_le_compat_pos; [apply npow_pos; auto|].
      assert (G2 : forall u v : R, 0 <= u -> v <= u + v).
      { intros u v U. setoid_replace v with (0 + v) at 1 by ring. apply le_le_plus_le; [auto|apply le_refl]. }
      apply G2, abs_nonneg.
  - apply (le_trans _ ((1 + 1) * (r * Rc d p ys 0))); [|apply (rad_Rc d p ys 0)].
    apply mul_le_compat_pos; [apply (le_trans _ _ _ le_0_1); setoid_replace (1 : R) with (1 + 0) at 1 by ring;
      apply le_le_plus_le; [apply le_refl|apply le_0_1]|].
    rewrite !(mulC _ (Rc d p ys 0)). apply mul_le_compat_pos; auto.
  - intros h Hh Ish eps He.
    destruct (sol_converges_nth d p ys 0 i h ltac:(lia) (abs_interval h r (le_trans _ _ _ Hh Hrho)) eps He) as [N0 HN].
    exists (S N0). intros N HN'. destruct N; [lia|].
    rewrite (Key h Hh Ish). unfold Z, step_solution. rewrite Ysol_nth by lia.
    assert (Eh : s + h - s == h) by ring.
    rewrite (tuple_nth_proper i _ _ (sol_proper d p ys 0 (s + h - s) h Eh) 0 0 (reflexivity _)).
    rewrite ps_sum_shift.
    setoid_replace (tuple_nth i ys 0 + (sol d p ys 0 h) \_ i - (tuple_nth i ys 0 + ps_sum (coeff d p ys i) h (S N)))
      with ((sol d p ys 0 h) \_ i - ps_sum (coeff d p ys i) h (S N)) by ring.
    apply HN. lia.
Qed.
End Run.

(* a run: points pt 0, ..., pt n with rational step sizes hs k, where pt (k+1) is the
   value of the solver's step of size hs k from pt k with weight exponent ks k, and hs k
   is in its domain *)
Definition run_valid {d} (p : (@mpoly R (S d))^(S d)) (pt : nat -> R^(S d)) (hs : nat -> Q) (ks : nat -> nat) n : Prop :=
  forall k, (k < n)%nat -> Qlt 0 (hs k) /\ inject_Q (hs k) <= rad d p (pt k) (ks k) /\
    forall i, (i <= d)%nat -> tuple_nth i (Ysol d p (pt k) (ks k) (inject_Q (hs k))) 0 == tuple_nth i (pt (S k)) 0.

(* times t0, t0 + hs 0, ... of the run *)
Definition run_time (hs : nat -> Q) t0 k := run_end hs k 0 t0.

Theorem run_correct d (p : (@mpoly R (S d))^(S d)) pt hs ks n t0 : (0 < n)%nat -> run_valid p pt hs ks n ->
  { y : R -> R^(S d) &
    ivp_solution (poly_field p) t0 (pt 0%nat) (run_time hs t0 n) y *
    (forall k, (k <= n)%nat -> y (run_time hs t0 k) == pt k) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) t0 (run_time hs t0 n)) *
    (forall z, ivp_solution (poly_field p) t0 (pt 0%nat) (run_time hs t0 n) z ->
       forall t, in_interval t0 (run_time hs t0 n) t -> z t == y t) }.
Proof.
  intros N V.
  assert (P1 : forall k, (k < n)%nat -> Qlt 0 (hs k)) by apply V.
  assert (P2 : forall k, (k < n)%nat -> h hs k <= rad d p (pt k) (ks k)) by apply V.
  assert (P3 := fun k i K => proj2 (proj2 (V k K)) i).
  set (Y := run_curve d p pt hs ks n 0 t0).
  assert (Y0 : Y t0 == pt 0%nat) by apply (run_curve_points d p pt hs ks n P1 P3 t0 0), Nat.le_0_l.
  assert (DY : ode_solution (poly_field p) t0 (run_time hs t0 n) Y)
    by (apply poly_solution; intros i Hi; apply (run_curve_deriv d p pt hs ks n P1 P2 P3 t0 i N Hi)).
  exists Y. split; [split; [split; [split|]|]|].
  - exact Y0.
  - exact DY.
  - intros k K. apply (run_curve_points d p pt hs ks n P1 P3 t0 k K).
  - intros i Hi. apply (solution_analytic d p _ _ Y i DY Hi).
  - intros z [Z0 DZ] t It. apply (tuple_nth_ext' _ _ 0 0). intros k K.
    apply (solution_unique d p t0 _ z _ DZ DY); auto; [|lia].
    intros m Hm. rewrite Z0, Y0. reflexivity.
Qed.
End Correct.

Lemma nth_map_seq {T} (f : nat -> T) n j x : (j < n)%nat -> nth j (map f (seq 0 n)) x = f j.
Proof. intros J. rewrite (nth_indep _ x (f 0%nat)) by (rewrite length_map, length_seq; auto). rewrite map_nth, seq_nth; auto. Qed.

(* trajectory of ballreal.v: the point after j steps is the solver's step function
   applied along the first j step sizes 2^-s of ss (z, point_spec). *)
Section BallTrajectory.
Context {d : nat} {ivp : APIVP (d := S d)} {Nmax : nat} (D : ivp_data ivp Nmax).

Definition step_sizes (l : list Z) j : Q := Qmake 1 (Z.to_pos (Z.shiftl 1 (nth j l 0%Z))).

Section Steps.
Variables (wp : nat) (ss : list Z)
  (Hss : run (Z.of_nat wp) (ball_rhs (Z.of_nat wp) d ivp.(ivp_rhs)) (ball_Fis (Z.of_nat wp) d D.(Fis)) (order Nmax (Z.of_nat wp)) ss (ball_y0 D (Z.of_nat wp)) <> None).

(* the weight exponents of the steps *)
Definition step_weights :=
  run_weight (Z.of_nat wp) (ball_rhs (Z.of_nat wp) d ivp.(ivp_rhs)) (ball_Fis (Z.of_nat wp) d D.(Fis)) (order Nmax (Z.of_nat wp)) ss (ball_y0 D (Z.of_nat wp)).

Lemma trajectory_run_valid : run_valid (@pA d ivp) (fun n => z D wp (firstn n ss)) (step_sizes ss) step_weights (length ss).
Proof.
  intros n J. unfold z.
  destruct (real_run_prefix d (@pA d ivp) Nmax (Z.of_nat wp) (wp0 wp) _ _ (order Nmax (Z.of_nat wp)) (order_le _ _) (encl_D D (Z.of_nat wp) (wp0 wp))
              ss (y0A D) (ball_y0 D (Z.of_nat wp)) (y0_inb D (Z.of_nat wp) (wp0 wp)) n J Hss) as [Hh E].
  rewrite E. set (y := real_run _ _ _ _ _ _ _ _ _ _ (firstn n ss) _ _ _) in *.
  split; [|split].
  - unfold Qlt. simpl. lia.
  - exact (le_trans _ _ _ (le_abs _) Hh).
  - intros i Hi. unfold next. destruct (seq_to_tuple _ _) as [t Ht]. cbn [proj1_sig].
    rewrite Ht, Ysol_nth by lia.
    rewrite (tuple_nth_proper i _ _ (sol_eq d (@pA d ivp) y _ (inject_Q (step_sizes ss n)) Hh (abs_interval _ _ Hh)) 0 0 (reflexivity _)).
    rewrite addC. reflexivity.
Qed.

Lemma step_sizes_time l : forall j (s : BR) q, (j <= length l)%nat -> s == inject_Q q ->
  run_time (step_sizes l) s j == inject_Q (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q (firstn j l) q).
Proof.
  unfold run_time. induction l as [|x l IH]; intros [|n] s q J Es; simpl in J; try lia; cbn [run_end firstn fold_left]; auto.
  assert (Sh : forall j k (s : BR), run_end (step_sizes (x :: l)) j (S k) s = run_end (step_sizes l) j k s)
    by (intros j0; induction j0; intros; simpl; auto).
  rewrite Sh. apply IH; [lia|]. unfold h. rewrite Es, <- archimedean.Qplus. reflexivity.
Qed.

Lemma points_correct : (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (y0A D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (points D wp ss) (0%Q, nil))))) 0 == nth i (snd (nth n (points D wp ss) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) (inject_Q 0) (inject_Q (time ss))) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (y0A D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  intros N. set (n := length ss).
  destruct (run_correct d (@pA d ivp) _ (step_sizes ss) step_weights n (inject_Q 0 : BR) N trajectory_run_valid) as [Y [[[[Y0 DY] P] An] U]].
  set (T := run_time (step_sizes ss) (inject_Q 0 : BR) n) in *.
  assert (Ej : forall j, (j <= n)%nat -> run_time (step_sizes ss) (inject_Q 0 : BR) j == inject_Q (time (firstn j ss))).
  { intros m J. unfold time. rewrite (injectQ_proper _ _ (Qred_correct _)). apply step_sizes_time; [auto|reflexivity]. }
  assert (ET : T == inject_Q (time ss)) by (unfold T; rewrite Ej by lia; unfold n; rewrite firstn_all; reflexivity).
  assert (L1 : T <= inject_Q (time ss)) by (rewrite ET; apply le_refl).
  assert (L2 : inject_Q (time ss) <= T) by (rewrite ET; apply le_refl).
  assert (Ij : forall j, (j <= n)%nat -> in_interval (inject_Q 0 : BR) T (run_time (step_sizes ss) (inject_Q 0 : BR) j)).
  { intros m J. pose proof (fun m M => proj1 (trajectory_run_valid m M)) as P1. split; [apply (run_end_ge _ n P1); lia|].
    unfold T, run_time.
    replace (run_end (step_sizes ss) n 0 (inject_Q 0 : BR)) with (run_end (step_sizes ss) (n - m) (0 + m) (run_end (step_sizes ss) m 0 (inject_Q 0 : BR)))
      by (rewrite <- run_end_app; f_equal; lia).
    apply (run_end_ge _ n P1). lia. }
  exists Y. split; [split; [split; [split|]|]|].
  - exact Y0.
  - exact (solution_restrict _ _ _ _ _ _ (le_refl _) L2 DY).
  - intros j' J i Hi. unfold points. rewrite nth_map_seq by lia. cbn [fst snd].
    rewrite nth_map_seq by lia. rewrite point_spec. unfold zi.
    rewrite (tuple_nth_indep _ i (inject_Q 0 : BR) 0) by lia.
    assert (Iy : in_interval (inject_Q 0 : BR) T (inject_Q (time (firstn j' ss)))) by (unfold in_interval; rewrite <- Ej by auto; apply Ij; auto).
    assert (Hi' : (i < S d)%nat) by lia.
    rewrite <- (deriv_proper _ _ _ _ (proj1 (is_derivative_components _ _ _ _) DY i Hi') _ _ (Ij j' J) Iy (Ej j' J)).
    apply (tuple_nth_proper i (Y (run_time (step_sizes ss) (inject_Q 0 : BR) j')) (z D wp (firstn j' ss))); [apply P; auto|reflexivity].
  - intros i Hi s Is. destruct (An i Hi s (conj (proj1 Is) (le_trans _ _ _ (proj2 Is) L2))) as [c [M [Rb [rho [A1 A2]]]]].
    exists c, M, Rb, rho. split; [exact A1|]. intros h0 Hh I. apply A2; auto. split; [apply I|apply (le_trans _ _ _ (proj2 I) L2)].
  - intros zf [Z0 DZ] t It. apply U; [split; [exact Z0|]|split; [apply It|apply (le_trans _ _ _ (proj2 It) L2)]].
    exact (solution_restrict _ _ _ _ _ _ (le_refl _) L1 DZ).
Qed.
End Steps.

(* the points of trajectory lie on the solution of the initial value problem,
   which is analytic and unique *)
Theorem trajectory_correct T k wmax : let ss := snd (choose_steps D T k wmax) in (0 < length ss)%nat ->
  { y : BR -> BR^(S d) &
    ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (y0A D) (inject_Q (time ss)) y *
    (forall n, (n <= length ss)%nat -> forall i, (i <= d)%nat ->
       tuple_nth i (y (inject_Q (fst (nth n (trajectory D T k wmax) (0%Q, nil))))) 0 == nth i (snd (nth n (trajectory D T k wmax) (0%Q, nil))) czero) *
    (forall i, (i <= d)%nat -> analytic_on (fun t => tuple_nth i (y t) 0) (inject_Q 0) (inject_Q (time ss))) *
    (forall z, ivp_solution (poly_field (@pA d ivp)) (inject_Q 0) (y0A D) (inject_Q (time ss)) z ->
       forall t, in_interval (inject_Q 0) (inject_Q (time ss)) t -> z t == y t) }.
Proof.
  cbv zeta. unfold trajectory. pose proof (choose_steps_grun D T k wmax) as G.
  destruct (choose_steps D T k wmax) as [w ss]. cbn [fst snd] in *. destruct G as [W G].
  apply points_correct. rewrite ZArith.Znat.Z2Nat.id by exact W.
  destruct (grun D w (guard wmax) (order Nmax w) ss (ball_y0 D w)) as [r|] eqn:E; [|congruence].
  rewrite (grun_run D w (guard wmax) (order Nmax w) ss _ r E). discriminate.
Qed.
End BallTrajectory.
