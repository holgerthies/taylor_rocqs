(* The complex instance of the solver of reach.v: sizes and bounds of complex balls,
   Gaussian rational coefficients, complex balls of complex ball reals, and the theorem
   solver_reaches for complex initial value problems. *)
From Stdlib Require Import ZArith QArith Qround Qabs Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean normedspace normedalgebra complex ball algebraball complexball.
Require Import tuple polyivp odesolution ballsolver breal brealcr reach.

(* sizes: cn b 2^-w is the l1 norm of the center *)
#[global] Instance complex_ball_size : BallSize cball := {| bt_m := cn; bt_e := ce |}.

Section CBounds.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.

Lemma cn_nonneg a : (0 <= cn a)%Z.
Proof. unfold cn. lia. Qed.

(* the l1 norm of the product of the centers *)
Lemma cn_mul_Z a b : (Z.abs (cr a * cr b - ci a * ci b) + Z.abs (cr a * ci b + ci a * cr b) <= cn a * cn b)%Z.
Proof.
  unfold cn.
  pose proof (Z.abs_triangle (cr a * cr b) (- (ci a * ci b))) as H1. pose proof (Z.abs_triangle (cr a * ci b) (ci a * cr b)) as H2.
  rewrite Z.abs_opp, !Z.abs_mul in H1. rewrite !Z.abs_mul in H2.
  replace (cr a * cr b + - (ci a * ci b))%Z with (cr a * cr b - ci a * ci b)%Z in H1 by ring.
  set (A := Z.abs (cr a)) in *. set (B := Z.abs (ci a)) in *. set (C := Z.abs (cr b)) in *. set (D := Z.abs (ci b)) in *.
  replace ((A + B) * (C + D))%Z with (A * C + B * D + (A * D + B * C))%Z by ring. lia.
Qed.

Lemma cbounded_mul a b x y : boundedE w a x -> boundedE w b y -> boundedE w (cb_mul w a b) (maj_mul x y).
Proof.
  intros [[? [? ?]] [? [Ca Ra]]] [[? [? ?]] [? [Cb Rb]]]. pose proof (p_ge1 w w0).
  cbn [bt_m bt_e complex_ball_size] in *.
  assert (P0 : (0 < Z.shiftl 1 w)%Z) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  pose proof (cn_nonneg a). pose proof (cn_nonneg b).
  set (X := (cn a * ce b + cn b * ce a + ce a * ce b)%Z).
  assert (X0 : (0 <= X)%Z) by (unfold X; nia).
  assert (U0 : (0 <= shr_up w X)%Z) by (pose proof (shr_up_spec w w0 X); nia).
  pose proof (shr_up_lt w w0 X).
  pose proof (shr_abs w w0 (cr a * cr b - ci a * ci b)). pose proof (shr_abs w w0 (cr a * ci b + ci a * cr b)).
  pose proof (cn_mul_Z a b).
  unfold boundedE, maj_mul; cbn [bt_m bt_e complex_ball_size mc mr mu]. cbn [ce cb_mul]. fold X.
  assert (Qa : (0 <= inject_Z (cn a))%Q) by (change 0%Q with (inject_Z 0); rewrite <- Zle_Qle; apply cn_nonneg).
  assert (Qb : (0 <= inject_Z (cn b))%Q) by (change 0%Q with (inject_Z 0); rewrite <- Zle_Qle; apply cn_nonneg).
  assert (Qea : (0 <= inject_Z (ce a))%Q) by (change 0%Q with (inject_Z 0); rewrite <- Zle_Qle; lia).
  assert (Qeb : (0 <= inject_Z (ce b))%Q) by (change 0%Q with (inject_Z 0); rewrite <- Zle_Qle; lia).
  split; [repeat split; nra|]. split; [lia|]. split.
  - apply (mul_center_Q (inject_Z (Z.shiftl 1 w)) _ _ (mr x) (mr y) _ _ (inject_Z (cn a)) (inject_Z (cn b))); auto;
      try exact Qa; try exact Qb; try (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
    change 2 with (inject_Z 2). unfold cn at 1. cbn [cr ci cb_mul].
    rewrite <- !inject_Z_mult, <- !inject_Z_plus, <- Zle_Qle. lia.
  - apply (mul_radius_Q (inject_Z (Z.shiftl 1 w)) _ _ _ _ _ _ (inject_Z (cn a)) (inject_Z (cn b)) (inject_Z (ce a)) (inject_Z (ce b)));
      auto; try exact Qa; try exact Qb; try (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
    change 3 with (inject_Z 3).
    rewrite <- !inject_Z_mult, <- !inject_Z_plus, <- Zle_Qle. unfold X in *. lia.
Qed.
End CBounds.

#[global] Instance complex_ball_bounds : BallBounds cball.
Proof.
  constructor; cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen complex_ball_ops].
  - intros w. unfold boundedE. cbn [bt_m bt_e complex_ball_size mc mr mu]. unfold cn. cbn [cb_zero cr ci ce].
    repeat split; try lra; try lia; change (inject_Z (Z.abs 0 + Z.abs 0)) with 0%Q; change (inject_Z 0) with 0%Q; lra.
  - intros w w0. pose proof (p_ge1 w w0). unfold boundedE. cbn [bt_m bt_e complex_ball_size mc mr mu]. unfold cn. cbn [cb_one cr ci ce].
    repeat split; try lra; try lia; [|change (inject_Z 0) with 0%Q; lra].
    rewrite Z.abs_eq by (rewrite Z.shiftl_1_l; apply Z.pow_nonneg; lia). rewrite inject_Z_plus. change (inject_Z (Z.abs 0)) with 0%Q. lra.
  - intros w a b x y [[? [? ?]] [? [? ?]]] [[? [? ?]] [? [? ?]]].
    unfold boundedE, maj_add in *; cbn [bt_m bt_e complex_ball_size cn cb_add cr ci ce mc mr mu] in *.
    repeat split; try lra; try lia; rewrite ?inject_Z_plus; [|lra].
    apply (Qle_trans _ (inject_Z (cn a) + inject_Z (cn b))); [|unfold cn in *; lra].
    rewrite <- inject_Z_plus, <- Zle_Qle. unfold cn. cbn [cb_add cr ci]. lia.
  - intros w a b x y w0. apply cbounded_mul, w0.
  - intros w c b x y w0 Hc Hb. apply cbounded_mul; auto.
    destruct Hc as [? [? [? ?]]]. unfold boundedE. cbn [bt_m bt_e complex_ball_size]. unfold cn. cbn [cb_real cr ci ce].
    change (Z.abs 0) with 0%Z. rewrite Z.add_0_r. repeat split; try apply H; auto.
  - intros w b x [? [? [? ?]]]. unfold bounded. cbn [m e cb_norm]. repeat split; try apply H; auto.
    rewrite Z.abs_eq by (apply cn_nonneg). auto.
  - intros w b r. split; reflexivity.
Qed.

(* complex balls of complex numbers over the ball reals: both parts at precision w + 2,
   rounded to precision w (radius <= 2 each) *)
#[global] Instance complex_approx : BallApprox (@cx BRealConstructive) cball := fun w x =>
  let a := round 2 (bs (re x) (Z.to_nat w + 2)) in let b := round 2 (bs (im x) (Z.to_nat w + 2)) in
  CB (m a) (m b) (e a + e b).

Lemma inb_round_BR w (x : BR) : (0 <= w)%Z -> @inb BRealConstructive w x (round 2 (bs x (Z.to_nat w + 2))).
Proof.
  intros w0. apply inb_toC. rewrite <- (Z2Nat.id w) at 1 by exact w0.
  apply inb_round. apply contains_toC.
Qed.

Lemma round_e (b : ball) : (0 <= e b <= 4)%Z -> (0 <= e (round 2 b) <= 2)%Z.
Proof.
  intros H. pose proof (shr_up_spec 2 ltac:(lia) (e b)) as U.
  pose proof (shr_up_lt 2 ltac:(lia) (e b)) as L. cbn [e round]. change (Z.of_nat 2) with 2%Z.
  change (Z.shiftl 1 2) with 4%Z in U, L. lia.
Qed.

#[global] Instance complex_approx_sound : ApproxSound (CR := BRealConstructive) (E := @cx BRealConstructive) (Bt := cball).
Proof.
  intros w w0 x. cbn [inbE complex_ball_sound bt_of complex_approx].
  apply inbC_parts; apply inb_round_BR, w0.
Qed.

#[global] Instance complex_size_sound : SizeSound (CR := BRealConstructive) (E := @cx BRealConstructive) (Bt := cball).
Proof.
  constructor.
  - intros w x b w0 H. apply (inbC_size w x b H).
  - intros w x w0. cbv [bt_of complex_approx bt_e complex_ball_size]. cbn [ce].
    pose proof (round_e _ (bs_e (re x) (Z.to_nat w + 2))). pose proof (round_e _ (bs_e (im x) (Z.to_nat w + 2))). lia.
Qed.

(* Gaussian rationals, kept in lowest terms, as coefficients *)
Record GQ := mkGQ { gre : Q; gim : Q }.

#[global] Instance GQ_setoid : Setoid GQ.
Proof. exists (@eq GQ). split; auto. intros a b c -> ->; auto. Defined.

#[global] Instance GQ_rawRing : @RawRing GQ _ :=
  {| zero := mkGQ 0 0; one := mkGQ 1 0;
     add := fun a b => mkGQ (Qred (gre a + gre b)%Q) (Qred (gim a + gim b)%Q);
     mul := fun a b => mkGQ (Qred (gre a * gre b - gim a * gim b)%Q) (Qred (gre a * gim b + gim a * gre b)%Q) |}.
#[global] Instance GQ_rawRingWithOpp : @RawRingWithOpp GQ _ _ :=
  {| opp := fun a => mkGQ (- gre a)%Q (- gim a)%Q |}.

(* round to nearest at precision w *)
Definition rnd (w : Z) (q : Q) : Z := Qfloor (q * inject_Z (Z.shiftl 1 w) + (1 # 2))%Q.

#[global] Instance complex_coeff_val `{CR : ConstructiveReals} : CoeffVal GQ (@cx CR) :=
  fun g => Cx (inject_Q (gre g)) (inject_Q (gim g)).
#[global] Instance complex_coeff_ball : CoeffBall GQ cball := fun w g => CB (rnd w (gre g)) (rnd w (gim g)) 1.
#[global] Instance complex_coeff_norm : CoeffNorm GQ := fun g => (Qabs (gre g) + Qabs (gim g))%Q.

Section Rnd.
Local Open Scope Q_scope.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let p := inject_Z (Z.shiftl 1 w).

Lemma p_pos : 0 < p.
Proof. pose proof (p_ge1 w w0). fold p in H. lra. Qed.

Lemma rnd_near q : Qabs (q * p - inject_Z (rnd w q)) <= 1 # 2.
Proof.
  unfold rnd. fold p. pose proof (Qfloor_le (q * p + (1 # 2))) as F1. pose proof (Qlt_floor (q * p + (1 # 2))) as F2.
  set (f := Qfloor _) in *. rewrite inject_Z_plus in F2. change (inject_Z 1) with 1 in F2.
  apply Qabs_Qle_condition. split; lra.
Qed.

Lemma rnd_err q : Qabs (q - (rnd w q # Z.to_pos (Z.shiftl 1 w))) * p <= 1 # 2.
Proof.
  assert (P0 : (0 < Z.shiftl 1 w)%Z) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  pose proof p_pos. rewrite <- (Qabs_pos p) by lra. rewrite <- Qabs_Qmult.
  setoid_replace ((q - (rnd w q # Z.to_pos (Z.shiftl 1 w))) * p) with (q * p - inject_Z (rnd w q)) using relation Qeq.
  - apply rnd_near.
  - pose proof (Qmake_mul_p (rnd w q) _ P0). fold p in H0. rewrite <- H0. ring.
Qed.

Lemma rnd_abs q : inject_Z (Z.abs (rnd w q)) <= Qabs q * p + (1 # 2).
Proof.
  pose proof (rnd_near q). pose proof p_pos.
  change (inject_Z (Z.abs (rnd w q))) with (Qabs (inject_Z (rnd w q))).
  rewrite <- (Qabs_pos p) by lra. rewrite <- Qabs_Qmult.
  pose proof (Qabs_triangle (q * p) (inject_Z (rnd w q) - q * p)).
  setoid_replace (q * p + (inject_Z (rnd w q) - q * p)) with (inject_Z (rnd w q)) using relation Qeq in H1 by ring.
  rewrite <- Qabs_opp in H. setoid_replace (- (q * p - inject_Z (rnd w q))) with (inject_Z (rnd w q) - q * p) using relation Qeq in H by ring.
  lra.
Qed.
End Rnd.

Section GaussCoeffs.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RRing : (ComRingTheory (A := R)).

Lemma inject_Q_sub (a b : Q) : inject_Q a - inject_Q b == (inject_Q (a - b)%Q : R).
Proof. unfold Qminus. rewrite archimedean.Qplus, Qneg. reflexivity. Qed.

#[global] Instance complex_coeffs_sound : CoeffsSound (CR := CR) (E := cx) (Bt := cball) (C := GQ).
Proof.
  constructor; cbv [c_val c_ball complex_coeff_val complex_coeff_ball].
  - split; cbn [re im zero cx_rawRing GQ_rawRing gre gim]; apply Q0.
  - split; cbn [re im one zero cx_rawRing GQ_rawRing gre gim]; [apply Q1|apply Q0].
  - intros a b. split; cbn [re im add cx_rawRing GQ_rawRing gre gim];
      rewrite (injectQ_proper _ _ (Qred_correct _)), archimedean.Qplus; reflexivity.
  - intros a b. split; cbn [re im mul cx_rawRing GQ_rawRing gre gim];
      rewrite (injectQ_proper _ _ (Qred_correct _)).
    + rewrite <- inject_Q_sub, !archimedean.Qmult. unfold minus. ring.
    + rewrite archimedean.Qplus, !archimedean.Qmult. ring.
  - intros w w0 g. split; [cbn [ce]; lia|].
    cbn [norm cx_normed_space cnorm re im minus add opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cr ci ce].
    set (P := Z.to_pos (Z.shiftl 1 w)).
    assert (E : abs (minus (inject_Q (gre g)) (inject_Q (rnd w (gre g) # P))) + abs (minus (inject_Q (gim g)) (inject_Q (rnd w (gim g) # P)))
      == (inject_Q (Qabs (gre g - (rnd w (gre g) # P)) + Qabs (gim g - (rnd w (gim g) # P)))%Q : R))
      by (rewrite !inject_Q_sub, !abs_inject_Q, archimedean.Qplus; reflexivity).
    apply (le_proper _ _ E _ _ (reflexivity _)). apply archimedean.Qle. unfold P.
    pose proof (rnd_err w w0 (gre g)). pose proof (rnd_err w w0 (gim g)). pose proof (p_pos w w0).
    assert (P0 : (0 < Z.shiftl 1 w)%Z) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
    pose proof (Qmake_mul_p 1 _ P0). change (inject_Z 1) with 1%Q in H2.
    apply (Qmult_le_r _ _ (inject_Z (Z.shiftl 1 w))); [exact H1|]. rewrite H2. lra.
Qed.
End GaussCoeffs.

#[global] Instance complex_coeff_norm_sound : CoeffNormSound GQ cball.
Proof.
  constructor; cbv [c_norm complex_coeff_norm].
  - intros c. pose proof (Qabs_nonneg (gre c)). pose proof (Qabs_nonneg (gim c)). lra.
  - unfold QArith_base.Qle; simpl; lia.
  - unfold QArith_base.Qle; simpl; lia.
  - intros a b. cbn [add GQ_rawRing gre gim]. rewrite !Qred_correct.
    pose proof (Qabs_triangle (gre a) (gre b)). pose proof (Qabs_triangle (gim a) (gim b)). lra.
  - intros a b. cbn [mul GQ_rawRing gre gim]. rewrite !Qred_correct.
    pose proof (Qabs_triangle (gre a * gre b) (- (gim a * gim b))) as T1.
    pose proof (Qabs_triangle (gre a * gim b) (gim a * gre b)) as T2.
    rewrite Qabs_opp, !Qabs_Qmult in T1. rewrite !Qabs_Qmult in T2.
    setoid_replace (gre a * gre b + - (gim a * gim b))%Q with (gre a * gre b - gim a * gim b)%Q using relation Qeq in T1 by ring.
    setoid_replace ((Qabs (gre a) + Qabs (gim a)) * (Qabs (gre b) + Qabs (gim b)))%Q
      with (Qabs (gre a) * Qabs (gre b) + Qabs (gim a) * Qabs (gim b) + (Qabs (gre a) * Qabs (gim b) + Qabs (gim a) * Qabs (gre b)))%Q
      using relation Qeq by ring. lra.
  - intros w w0 c. pose proof (p_ge1 w w0). pose proof (Qabs_nonneg (gre c)). pose proof (Qabs_nonneg (gim c)).
    unfold boundedE. cbv [c_ball complex_coeff_ball]. cbn [bt_m bt_e complex_ball_size mc mr mu]. unfold cn. cbn [cr ci ce].
    repeat split; try lra; try lia.
    + rewrite inject_Z_plus. pose proof (rnd_abs w w0 (gre c)). pose proof (rnd_abs w w0 (gim c)). lra.
    + change (inject_Z 1) with 1%Q. lra.
Qed.

(* the solver reaches every time T up to which a solution of a complex IVP with
   Gaussian rational coefficients exists *)
Corollary solver_reaches_complex {d} {ivp : APIVP (C := GQ) (d := S d)} {Nmax : nat}
  (D : ivp_data (E := @cx BRealConstructive) ivp Nmax) (HN : (1 <= Nmax)%nat)
  (Y : BR -> @tuple (S d) (@cx BRealConstructive)) (T : Q) :
  ivp_solution (poly_field (pE (E := @cx BRealConstructive) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0, forall wmax, (w0 <= wmax)%Z ->
    exists k0, forall k, (k0 <= k)%nat -> (T <= time (snd (choose_steps (Bt := cball) D T k wmax)))%Q.
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := cball) D HN Y T). Qed.
