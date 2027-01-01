(*
   The solver for real problems with rational coefficients

   The points of the computed trajectory are real numbers (BReal). Their balls come from
   runs of the solver at increasing precision.

   Definitions:
     trajectory D T Nmax k wmax == the times and points after each step, until time T, with
         orders at most Nmax, at most k steps and precision at most wmax
     endpoint D T Nmax k wmax == only the last time and point
     endpoint_at D T Nmax k wmax == the same, but exactly at the time T instead of after it
     reaches T steps == the steps reach T; can be checked by native_compute
     point D Nmax wp steps i == component i of the point after the steps
     z == the exact solution after the steps, over the ball reals

   Main results:
     point_spec : point is the exact solution after the steps
     reaches_spec : if reaches T steps is true, then the steps reach T
*)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import ConstructiveCauchyReals ConstructiveCauchyAbs ConstructiveRcomplete ConstructiveMinMax Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers mpolynomial polyivp transfer trajectory ball.
Require Import ballreals ballstep ballsolver coefficients.

(** * Trajectories *)
Import ListNotations.

#[global] Instance real_coeff_val `{CR : ConstructiveReals} : CoeffVal Qr (CRcarrier CR) := fun c => inject_Q (qr c).
#[global] Instance real_coeff_ball : CoeffBall Qr ball := fun w c n => of_Q w (qr c * (1 # n))%Q.

Section RealCoeffs.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

#[global] Instance real_coeffs_sound : CoeffsSound (CR := CR) (E := A) (Bt := ball) (C := Qr).
Proof.
  constructor; cbv [c_val c_ball real_coeff_val real_coeff_ball].
  - simpl. rewrite Q0. reflexivity.
  - simpl. rewrite Q1. reflexivity.
  - intros a b. cbn [qr add Qr_rawRing]. rewrite Qred_correct, archimedean.Qplus. reflexivity.
  - intros a b. cbn [qr mul Qr_rawRing]. rewrite Qred_correct, archimedean.Qmult. reflexivity.
  - intros w w0 c n. apply (inb_proper w (inject_Q (qr c * (1 # n))%Q)); [|apply inb_of_Q, w0].
    rewrite Qmult_comm, archimedean.Qmult. reflexivity.
Qed.
End RealCoeffs.

#[global] Instance real_approx : BallApprox BR ball := fun w x => bs x (Z.to_N w).

#[global] Instance real_approx_sound : ApproxSound (CR := BRealConstructive) (E := BR) (Bt := ball).
Proof.
  intros w w0 x. cbn [inbE real_ball_sound]. apply inb_toC.
  pose proof (contains_toC x (Z.to_N w)) as C. rewrite Z2N.id in C; auto.
Qed.

(** * Real balls *)
#[global] Instance real_ball_type : BallType Qr ball | 10 := {}.

(* the balls Bt of the solver as fixed-point balls *)
Class ToBall (Bt : Type) := to_ball : Bt -> ball.
Class ToBallSound (Bt : Type) `{BO : BallOps Bt} `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{TB : !ToBall Bt} :=
  to_ball_inb w (x : BR) (b : Bt) : inbE (CR := BRealConstructive) (E := BR) (Bt := Bt) w x b -> inb (R := BRealConstructive) w x (to_ball b).

#[global] Instance ball_to_ball : ToBall ball := fun b => b.
#[global] Instance ball_to_ball_sound : ToBallSound ball.
Proof. intros w x b H. exact H. Qed.

Definition rational_start {d} (ivp : APIVP (C := Qr) (d := S d)) : BR^(S d) := tuple_map c_val ivp.(ivp_y0).

Section Runs.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context {d : nat} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp).

Definition small w (b : ball) n :=
  Qle_bool (Qmake (e b) (Z.to_pos (Z.shiftl 1 w))) (2 ^ (n - 2)).

(* the run at the first precision w, w raised by the factor 3/2 at most fuel times,
   after which all radii are <= 2^(n-2).  The Taylor order grows with w and is not bounded by
   Nmax, as the steps are fixed and only a higher order makes the result more precise *)
Fixpoint approx steps (n w : Z) (fuel : nat) : option (Z * Bt^(S d)) :=
  match brun (Bt := Bt) D w (order (Z.to_nat w) w) steps with
  | Some r =>
    if forallb (fun b => small w (to_ball b) n) (proj1_sig r) then Some (w, r)
    else match fuel with O => None | S f => approx steps n (3 * w / 2) f end
  | None => match fuel with O => None | S f => approx steps n (3 * w / 2) f end
  end.

Lemma approx_spec steps n fuel : forall w w' r, (0 <= w)%Z -> approx steps n w fuel = Some (w', r) ->
  (0 <= w')%Z /\ brun (Bt := Bt) D w' (order (Z.to_nat w') w') steps = Some r.
Proof.
  induction fuel as [|f IH]; intros w w' r W E; cbn [approx] in E;
    destruct (brun (Bt := Bt) D w (order (Z.to_nat w) w) steps) as [r'|] eqn:R; try destruct forallb;
    try discriminate; try (injection E as <- <-; auto); apply (IH (3 * w / 2)%Z); auto; apply Z.div_pos; lia.
Qed.
End Runs.

Section Point.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.
Context {d : nat} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (Nmax wp : nat) (steps : list Z).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

Definition pA : (@mpoly BR (S d))^(S d) := pE (E := BR) d ivp.(ivp_rhs).

Lemma start_rational : start D = rational_start ivp ->
  forall i, (i < S d)%nat -> tuple_nth i (start D) 0 == inject_Q (qr (tuple_nth i ivp.(ivp_y0) (mkQr 0))).
Proof.
  intros E i Hi. unfold rational_start in *. rewrite E.
  rewrite (tuple_nth_indep _ i 0 (c_val (mkQr 0))) by auto.
  rewrite (tuple_map_nth c_val _ _ _ (mkQr 0)); auto. reflexivity.
Qed.

Lemma wp0 : (0 <= Z.of_nat wp)%Z. Proof. lia. Qed.

Definition z : BR^(S d) :=
  exact_run (CR := BRealConstructive) pA (start D)
    (fun k => qpow 2 (run_weight (Z.of_nat wp) (ball_rhs (Z.of_nat wp) d ivp.(ivp_rhs)) (ball_coeffs (Z.of_nat wp) d ivp.(ivp_rhs))
                        (const_order (order Nmax (Z.of_nat wp)) steps) (ball_y0 D (Z.of_nat wp)) k))
    (step_sizes steps) (length steps).

Lemma z_inb w N r : (0 <= w)%Z -> brun (Bt := Bt) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) steps <> None ->
  brun (Bt := Bt) D w N steps = Some r -> trel (inbE (CR := BRealConstructive) (E := BR) (Bt := Bt) w) z r.
Proof.
  intros W Hc E.
  pose proof (run_sound (CR := BRealConstructive) (Bt := Bt) d pA (Z.of_nat wp) wp0 _ _ (encl_D (Z.of_nat wp) wp0) _
    (start D) _ (y0_inb D (Z.of_nat wp) wp0) Hc w W _ _ (encl_D w W) _ (y0_inb D w W) (length steps)) as X.
  rewrite const_order_snd in X. apply (X ltac:(unfold const_order; rewrite length_map; apply le_n) (const_order N steps) r); [|exact E].
  rewrite firstn_all. apply const_order_snd.
Qed.

Definition zi i := tuple_nth i z (inject_Q 0).

(* ball k of component i: the ball of the run at the first precision w >= k at which
   all radii are <= 2^(w-k-2) (approx), rounded to precision k; if there is none, a ball
   of the framework value itself *)
Definition point_ball i (k : N) : ball :=
  match approx D steps (- Z.of_N k) (20 + Z.of_N k) 10 with
  | Some (w, r) => let b := to_ball (tuple_nth i r (bt_zero w)) in
    if Z.leb (Z.of_N k) w && Z.leb 0 (e b) && Z.leb (e b) (Z.shiftl 1 (w - Z.of_N k))
    then round (Z.to_N (w - Z.of_N k)) b else ofC_ball (toC (zi i)) k
  | None => ofC_ball (toC (zi i)) k
  end.

Lemma point_ball_e i k : (0 <= e (point_ball i k) <= 4)%Z.
Proof.
  unfold point_ball. destruct approx as [[w r]|]; [|apply ofC_e].
  destruct (Z.leb_spec (Z.of_N k) w), (Z.leb_spec 0 (e (to_ball (tuple_nth i r (bt_zero w))))),
    (Z.leb_spec (e (to_ball (tuple_nth i r (bt_zero w)))) (Z.shiftl 1 (w - Z.of_N k))); cbn [andb]; try apply ofC_e.
  apply round_e; auto. rewrite pw_spec, Z2N.id, <- Z.shiftl_1_l by lia. lia.
Qed.

Lemma point_ball_in i (Hi : (i < S d)%nat) (Hc : brun (Bt := Bt) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) steps <> None) :
  contains (toC (zi i)) (point_ball i).
Proof.
  intros k. unfold point_ball.
  destruct (approx D steps (- Z.of_N k) (20 + Z.of_N k) 10) as [[w r]|] eqn:A; [|apply ofC_in].
  destruct (Z.leb_spec (Z.of_N k) w) as [K|]; cbn [andb]; [|apply ofC_in].
  destruct (Z.leb 0 (e (to_ball (tuple_nth i r (bt_zero w))))), (Z.leb (e (to_ball (tuple_nth i r (bt_zero w)))) _); cbn [andb]; try apply ofC_in.
  destruct (approx_spec D steps (- Z.of_N k) 10 (20 + Z.of_N k) w r (ltac:(lia)) A) as [W R].
  pose proof (z_inb w (order (Z.to_nat w) w) r W Hc R i Hi (inject_Q 0) (bt_zero w)) as N. apply to_ball_inb in N. apply inb_toC in N.
  apply inb_round. rewrite N2Z.inj_add, Z2N.id by lia. replace (Z.of_N k + (w - Z.of_N k))%Z with w by lia.
  exact N.
Qed.

Lemma point_ball_overlap i (Hi : (i < S d)%nat) rc (E : brun (Bt := Bt) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) steps = Some rc) k l :
  QArith_base.Qle (Qabs (ball_center k (point_ball i k) - ball_center l (point_ball i l)))
    (ball_radius k (point_ball i k) + ball_radius l (point_ball i l)).
Proof. apply overlap_of. exists (toC (zi i)). apply point_ball_in; auto. rewrite E. discriminate. Qed.

(* the record is built from lemmas about point_ball only, so that native_compute, which
   evaluates all arguments, does not compute the framework value zi i *)
Definition point_at i (Hi : (i < S d)%nat) (o : option (Bt^(S d))) :
  brun (Bt := Bt) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) steps = o -> BReal :=
  match o with
  | Some rc => fun E => mkBReal (point_ball i) _ (point_ball_e i)
      (exp_of_ball0 _ (point_ball_e i) (point_ball_overlap i Hi rc E)) (point_ball_overlap i Hi rc E)
  | None => fun _ => zi i
  end.

Lemma point_at_spec i Hi o E : (point_at i Hi o E : BR) == zi i.
Proof.
  destruct o as [rc|]; [|reflexivity]. apply (proj2 (req_iff _ _)). change (beq (point_at i Hi (Some rc) E) (zi i)). apply (proj2 (beq_toC _ _)). apply toC_contains. apply point_ball_in; auto. rewrite E. discriminate.
Qed.

Definition point (i : nat) : BReal :=
  match lt_dec i (S d) with
  | left Hi => point_at i Hi _ eq_refl
  | right _ => zi i
  end.

Lemma point_spec i : (point i : BR) == zi i.
Proof.
  unfold point. destruct (lt_dec i (S d)) as [Hi|]; [apply point_at_spec|reflexivity].
Qed.
End Point.

Section Trajectories.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.

Definition points {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (Nmax wp : nat) (steps : list Z)
  : list (Q * list BReal) :=
  map (fun n => let steps' := firstn n steps in (time steps', map (point D Nmax wp steps') (List.seq 0 (S d))))
      (List.seq 0 (S (length steps))).

Definition trajectory {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (T : Q) (Nmax k : nat) (wmax : Z)
  : list (Q * list BReal) :=
  let '(w, steps) := choose_steps (Bt := Bt) D T Nmax k wmax in points D Nmax (Z.to_nat w) steps.

Definition endpoint {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (T : Q) (Nmax k : nat) (wmax : Z)
  : Q * list BReal :=
  let '(w, steps) := choose_steps (Bt := Bt) D T Nmax k wmax in (time steps, map (point D Nmax (Z.to_nat w) steps) (List.seq 0 (S d))).

(* the steps, and then smaller ones of size 2^-s for s <= w, as long as they end before T;
   together they end exactly at T if T is a multiple of 2^-w *)
Definition steps_to (T : Q) (w : nat) (steps : list Z) : list Z :=
  snd (fold_left (fun '(r, l) s => let h := step_length s in
    if Qle_bool h r then (Qred (r - h), l ++ [s]) else (r, l)) (steps ++ map Z.of_nat (List.seq 0 (S w))) (T, [])).

(* as endpoint, but it ends exactly at T, unless a smaller step fails, which the time shows *)
Definition endpoint_at {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (T : Q) (Nmax k : nat) (wmax : Z)
  : Q * list BReal :=
  let '(w, steps) := choose_steps (Bt := Bt) D T Nmax k wmax in
  let steps := match brun (Bt := Bt) D w (order Nmax w) (steps_to T (Z.to_nat w) steps) with
            | Some _ => steps_to T (Z.to_nat w) steps | None => steps end in
  (time steps, map (point D Nmax (Z.to_nat w) steps) (List.seq 0 (S d))).
End Trajectories.

Definition reaches (T : Q) (steps : list Z) : bool := (Nat.ltb 0 (length steps) && Qle_bool T (time steps))%bool.

Lemma reaches_spec T steps : reaches T steps = true -> (0 < length steps)%nat /\ (T <= time steps)%Q.
Proof. unfold reaches. intros E. apply andb_prop in E as [L R]. split; [apply Nat.ltb_lt, L|apply Qle_bool_iff, R]. Qed.
