(* Trajectories of polynomial IVPs as constructive reals.

   This is the real instance of the generic ball solver (ballsolver.v): coefficients are
   rationals in lowest terms (Qr), values are BReals and balls are real balls.
   The derivative polynomials are computed once over Qr.
   Mapped to balls, they enclose the derivative polynomials over any archimedean
   field (enclosure_data), so by run_sound (ballstep.v) every ball run encloses the
   framework trajectory exact_run.  A point of the trajectory is a BReal (breal.v)
   whose ball k is the ball of a run at a precision w >= k, rounded to precision k,
   or, if no run gives a small enough ball, a ball of the framework value itself.
   Either way the framework value lies in the ball, so the value of the point is the
   framework value without any assumption on the ball computation (point_spec). *)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib.Reals Require Import ConstructiveCauchyReals ConstructiveCauchyAbs ConstructiveRcomplete.
From Stdlib.Reals.Abstract Require Import ConstructiveReals ConstructiveMinMax.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import qpower algebra archimedean tuple polynomial polyivp liederiv formalsolution coqreals.
Require Import qr transfer ball algebraball ballstep ballsolver breal brealcr.
Import ListNotations.

(* the real instance of the ball solver (ballsolver.v): coefficients Qr, values in the
   reals, real balls *)
#[global] Instance real_coeff_val `{CR : ConstructiveReals} : CoeffVal Qr (CRcarrier CR) := fun c => inject_Q (qr c).
#[global] Instance real_coeff_ball : CoeffBall Qr ball := fun w c => of_Q w (qr c).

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
  - intros w w0 c. apply inb_of_Q, w0.
Qed.
End RealCoeffs.

(* balls of ball reals at precision w *)
#[global] Instance real_approx : BallApprox BR ball := fun w x => bs x (Z.to_nat w).

#[global] Instance real_approx_sound : ApproxSound (CR := BRealConstructive) (E := BR) (Bt := ball).
Proof.
  intros w w0 x. cbn [inbE real_ball_sound]. apply inb_toC.
  pose proof (contains_toC x (Z.to_nat w)) as C. rewrite Z2Nat.id in C; auto.
Qed.

(* the rational initial value of the IVP *)
Definition rational_start {d} (ivp : APIVP (C := Qr) (d := S d)) : BR^(S d) := tuple_map c_val ivp.(ivp_y0).

Section Runs.
Context {d : nat} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax).

Definition small w (b : ball) n :=
  Qle_bool (Qmake (e b) (Z.to_pos (Z.shiftl 1 w))) (2 ^ (n - 2)).

(* the run at the first precision w, w doubled at most fuel times, after which all
   radii are <= 2^(n-2) *)
Fixpoint approx ss (n w : Z) (fuel : nat) : option (Z * ball^(S d)) :=
  match brun (Bt := ball) D w (order Nmax w) ss with
  | Some r =>
    if forallb (fun b => small w b n) (proj1_sig r) then Some (w, r)
    else match fuel with O => None | S f => approx ss n (2 * w) f end
  | None => match fuel with O => None | S f => approx ss n (2 * w) f end
  end.

Lemma approx_spec ss n fuel : forall w w' r, (0 <= w)%Z -> approx ss n w fuel = Some (w', r) ->
  (0 <= w')%Z /\ brun (Bt := ball) D w' (order Nmax w') ss = Some r.
Proof.
  induction fuel as [|f IH]; intros w w' r W E; cbn [approx] in E;
    destruct (brun (Bt := ball) D w (order Nmax w) ss) as [r'|] eqn:R; try destruct forallb;
    try discriminate; try (injection E as <- <-; auto); apply (IH (2 * w)%Z); auto; lia.
Qed.
End Runs.

Section Point.
Context {d : nat} {ivp : APIVP (C := Qr) (d := S d)} {Nmax : nat} (D : ivp_data (E := BR) ivp Nmax) (wp : nat) (ss : list Z).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

(* the framework runs over the ball reals BR *)
Definition pA : (@mpoly BR (S d))^(S d) := pE (E := BR) d ivp.(ivp_rhs).
Definition y0A : BR^(S d) := start D.

Lemma encl_D w (w0 : (0 <= w)%Z) :
  encl (CR := BRealConstructive) d pA Nmax w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)).
Proof. rewrite (Fis_ok D). apply enclosure_data; auto. Qed.

Lemma y0_inb w (w0 : (0 <= w)%Z) : trel (inb w) y0A (ball_y0 D w).
Proof.
  intros i Hi a b. unfold y0A, ball_y0.
  rewrite (tuple_map_nth _ _ _ _ czero), (tuple_nth_indep _ i a czero); auto. exact (real_approx_sound w w0 _).
Qed.

(* for a rational start, y0A is the initial value of the IVP *)
Lemma y0A_rational : start D = rational_start ivp ->
  forall i, (i < S d)%nat -> tuple_nth i y0A 0 == inject_Q (qr (tuple_nth i ivp.(ivp_y0) (mkQr 0))).
Proof.
  intros E i Hi. unfold y0A, rational_start in *. rewrite E.
  rewrite (tuple_nth_indep _ i 0 (c_val (mkQr 0))) by auto.
  rewrite (tuple_map_nth c_val _ _ _ (mkQr 0)); auto. reflexivity.
Qed.

Lemma wp0 : (0 <= Z.of_nat wp)%Z. Proof. lia. Qed.

(* the framework trajectory after the steps ss; the run at precision wp supplies the proofs
   that the steps are inside the domain of the framework solution *)
Definition z : BR^(S d) :=
  exact_run (CR := BRealConstructive) d pA Nmax (Z.of_nat wp) wp0 _ _ (order Nmax (Z.of_nat wp)) (order_le _ _) (encl_D (Z.of_nat wp) wp0) ss y0A (ball_y0 D (Z.of_nat wp)) (y0_inb (Z.of_nat wp) wp0).

Lemma z_inb w N r : (0 <= w)%Z -> (N <= Nmax)%nat -> brun (Bt := ball) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss <> None ->
  brun (Bt := ball) D w N ss = Some r -> trel (inb w) z r.
Proof.
  intros W HN Hc E.
  apply (run_sound d pA Nmax (Z.of_nat wp) wp0 _ _ (order Nmax (Z.of_nat wp)) (order_le _ _) (encl_D (Z.of_nat wp) wp0) w W _ _ N HN (encl_D w W)
           ss y0A _ (y0_inb (Z.of_nat wp) wp0) _ r (y0_inb w W)); auto.
Qed.

Definition zi i := tuple_nth i z (inject_Q 0).

(* ball k of component i: the ball of the run at the first precision w >= k at which
   all radii are <= 2^(w-k-2) (approx), rounded to precision k; if there is none, a ball
   of the framework value itself *)
Definition point_ball i (k : nat) : ball :=
  match approx D ss (- Z.of_nat k) (Z.max 16 (20 + Z.of_nat k)) 6 with
  | Some (w, r) => let b := tuple_nth i r bzero in
    if Z.leb (Z.of_nat k) w && Z.leb 0 (e b) && Z.leb (e b) (Z.shiftl 1 (w - Z.of_nat k))
    then round (Z.to_nat (w - Z.of_nat k)) b else ofC_ball (toC (zi i)) k
  | None => ofC_ball (toC (zi i)) k
  end.

Lemma point_ball_e i k : (0 <= e (point_ball i k) <= 4)%Z.
Proof.
  unfold point_ball. destruct approx as [[w r]|]; [|apply ofC_e].
  destruct (Z.leb_spec (Z.of_nat k) w), (Z.leb_spec 0 (e (tuple_nth i r bzero))),
    (Z.leb_spec (e (tuple_nth i r bzero)) (Z.shiftl 1 (w - Z.of_nat k))); cbn [andb]; try apply ofC_e.
  apply round_e; auto. rewrite pw_spec, Z2Nat.id, <- Z.shiftl_1_l by lia. lia.
Qed.

Lemma point_ball_in i (Hi : (i < S d)%nat) (Hc : brun (Bt := ball) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss <> None) :
  contains (toC (zi i)) (point_ball i).
Proof.
  intros k. unfold point_ball.
  destruct (approx D ss (- Z.of_nat k) (Z.max 16 (20 + Z.of_nat k)) 6) as [[w r]|] eqn:A; [|apply ofC_in].
  destruct (Z.leb_spec (Z.of_nat k) w) as [K|]; cbn [andb]; [|apply ofC_in].
  destruct (Z.leb 0 (e (tuple_nth i r bzero))), (Z.leb (e (tuple_nth i r bzero)) _); cbn [andb]; try apply ofC_in.
  destruct (approx_spec D ss (- Z.of_nat k) 6 (Z.max 16 (20 + Z.of_nat k)) w r (ltac:(lia)) A) as [W R].
  pose proof (z_inb w (order Nmax w) r W (ltac:(unfold order; lia)) Hc R i Hi (inject_Q 0) bzero) as N. apply inb_toC in N.
  apply inb_round. rewrite Nat2Z.inj_add, Z2Nat.id by lia. replace (Z.of_nat k + (w - Z.of_nat k))%Z with w by lia.
  exact N.
Qed.

Lemma point_ball_overlap i (Hi : (i < S d)%nat) rc (E : brun (Bt := ball) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss = Some rc) k l :
  QArith_base.Qle (Qabs (ball_center k (point_ball i k) - ball_center l (point_ball i l)))
    (ball_radius k (point_ball i k) + ball_radius l (point_ball i l)).
Proof. apply (overlap_of (toC (zi i))). apply point_ball_in; auto. rewrite E. discriminate. Qed.

(* the record is built from lemmas about point_ball only, so that vm_compute, which
   evaluates all arguments, does not compute the framework value zi i *)
Definition point_at i (Hi : (i < S d)%nat) (o : option (ball^(S d))) :
  brun (Bt := ball) D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss = o -> BReal :=
  match o with
  | Some rc => fun E => let mb := (Z.abs (m (point_ball i 0%nat)) + 8)%Z in
      mkBReal (point_ball i) mb (eq_refl mb) (point_ball_e i) (point_ball_overlap i Hi rc E)
  | None => fun _ => zi i
  end.

Lemma point_at_spec i Hi o E : (point_at i Hi o E : BR) == zi i.
Proof.
  destruct o as [rc|]; [|reflexivity]. apply (proj2 (req_iff _ _)). change (beq (point_at i Hi (Some rc) E) (zi i)). apply (proj2 (beq_toC _ _)). apply toC_contains. apply point_ball_in; auto. rewrite E. discriminate.
Qed.

(* component i of the trajectory after the steps ss *)
Definition point (i : nat) : BReal :=
  match lt_dec i (S d) with
  | left Hi => point_at i Hi _ eq_refl
  | right _ => zi i
  end.

(* the point is the framework solution after the steps ss *)
Lemma point_spec i : (point i : BR) == zi i.
Proof.
  unfold point. destruct (lt_dec i (S d)) as [Hi|]; [apply point_at_spec|reflexivity].
Qed.
End Point.

(* the times and the components after 0, 1, ..., all of the steps ss, which run at
   precision wp *)
Definition points {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax} (D : ivp_data (E := BR) ivp Nmax) wp (ss : list Z)
  : list (Q * list BReal) :=
  map (fun n => let ss' := firstn n ss in (time ss', map (point D wp ss') (List.seq 0 (S d))))
      (List.seq 0 (S (length ss))).

(* the trajectory until time T, with at most k steps and precision at most wmax *)
Definition trajectory {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax} (D : ivp_data (E := BR) ivp Nmax) (T : Q) (k : nat) (wmax : Z)
  : list (Q * list BReal) :=
  let '(w, ss) := choose_steps D T k wmax in points D (Z.to_nat w) ss.

(* only the last point *)
Definition endpoint {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax} (D : ivp_data (E := BR) ivp Nmax) (T : Q) (k : nat) (wmax : Z)
  : Q * list BReal :=
  let '(w, ss) := choose_steps D T k wmax in (time ss, map (point D (Z.to_nat w) ss) (List.seq 0 (S d))).

(* the data from derivative polynomials F computed beforehand with
     Definition F := Eval vm_compute in Fis (prepare ivp Nmax).
   the VM checks that F is the result of prepare *)
Abbreviation checked_data F ivp Nmax :=
  (@Build_ivp_data Qr _ _ _ BR _ ivp Nmax F (@eq_refl _ F <: F = @Fis Qr Qr_setoid Qr_rawRing Qr_rawRingWithOpp BR _ ivp Nmax
     (@prepare Qr Qr_setoid Qr_rawRing Qr_rawRingWithOpp BR (@real_coeff_val BRealConstructive) _ ivp Nmax)) (rational_start ivp)).

(* a run reaches time T: it takes a step, and its steps add up to at least T.  Checked by
   vm_compute as reaches T (snd (choose_steps D T k wmax)) = true, which runs choose_steps once *)
Definition reaches (T : Q) (ss : list Z) : bool := (Nat.ltb 0 (length ss) && Qle_bool T (time ss))%bool.

Lemma reaches_spec T ss : reaches T ss = true -> (0 < length ss)%nat /\ (T <= time ss)%Q.
Proof. unfold reaches. intros E. apply andb_prop in E as [L R]. split; [apply Nat.ltb_lt, L|apply Qle_bool_iff, R]. Qed.
