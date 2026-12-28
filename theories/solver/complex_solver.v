(*
   The solver for complex problems with Gaussian rational coefficients

   Definitions:
     complex_approx, complex_coeff_ball == the complex balls for a point and for a
         coefficient

   Instances:
     complex_approx_sound, complex_approx_rounded == the balls for points are sound, and
         their diameters are bounded
     complex_coeffs_sound, complex_coeff_norm_sound == the same for the coefficients

   Main results:
     solver_reaches_complex : the solver reaches every time up to which a complex
         solution exists
*)
From Stdlib Require Import ZArith QArith Qround Qabs Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polyivp normedspace complex odesolution polyode ball ballreals rounding complexball.
Require Import coefficients ballsolver stepbounds error reach.

#[global] Instance complex_approx : BallApprox (@cx BRealConstructive) cball := fun w x =>
  let a := round 2 (bs (re x) (Z.to_N w + 2)) in let b := round 2 (bs (im x) (Z.to_N w + 2)) in
  CB (m a) (m b) (e a + e b).

Lemma inb_round_BR w (x : BR) : (0 <= w)%Z -> @inb BRealConstructive w x (round 2 (bs x (Z.to_N w + 2))).
Proof.
  intros w0. apply inb_toC. rewrite <- (Z2N.id w) at 1 by exact w0.
  apply inb_round. apply contains_toC.
Qed.

Lemma round_e (b : ball) : (0 <= e b <= 4)%Z -> (0 <= e (round 2 b) <= 2)%Z.
Proof.
  intros H. destruct (round_cases 2 b) as [[_ [_ ->]]| ->]; [cbn; lia|].
  pose proof (shr_up_spec 2 ltac:(lia) (e b)) as U.
  pose proof (shr_up_lt 2 ltac:(lia) (e b)) as L. cbn [e]. change (Z.of_N 2) with 2%Z.
  change (Z.shiftl 1 2) with 4%Z in U, L. lia.
Qed.

#[global] Instance complex_approx_sound : ApproxSound (CR := BRealConstructive) (E := @cx BRealConstructive) (Bt := cball).
Proof.
  intros w w0 x. cbn [inbE complex_ball_sound bt_of complex_approx].
  apply inbC_parts; apply inb_round_BR, w0.
Qed.

#[global] Instance complex_approx_rounded : ApproxRounded (CR := BRealConstructive) (E := @cx BRealConstructive) (Bt := cball).
Proof.
  intros w x q w0 Hq. pose proof (bound_nonneg _ _ Hq). cbn [bt_diam complex_ball_ops bt_loss complex_rounding]. rewrite size_ulp.
  pose proof (round_e _ (bs_e (re x) (Z.to_N w + 2))). pose proof (round_e _ (bs_e (im x) (Z.to_N w + 2))).
  apply Qmult_le_compat_r; [|discriminate]. apply (Qle_trans _ (inject_Z 8)); [|change (inject_Z 8) with 8%Q; lra].
  rewrite <- Zle_Qle. cbv [bt_of complex_approx]. cbn [ce]. lia.
Qed.

Definition rnd (w : Z) (q : Q) : Z := Qfloor (q * inject_Z (Z.shiftl 1 w) + (1 # 2))%Q.

#[global] Instance complex_coeff_val `{CR : ConstructiveReals} : CoeffVal GQ (@cx CR) :=
  fun g => Cx (inject_Q (gre g)) (inject_Q (gim g)).
#[global] Instance complex_coeff_ball : CoeffBall GQ cball := fun w g n =>
  CB (rnd w (gre g * (1 # n))) (rnd w (gim g * (1 # n))) 1.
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
  - intros w w0 g0 n. set (g := mkGQ (gre g0 * (1 # n)) (gim g0 * (1 # n))).
    apply (inbE_proper w (Cx (inject_Q (gre g)) (inject_Q (gim g)))).
    { split; cbn [re im vscale cx_vector_space cx_scale g gre gim]; rewrite Qmult_comm, archimedean.Qmult; reflexivity. }
    split; [cbn [ce]; lia|].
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

#[global] Instance complex_coeff_norm_sound `{CR : ConstructiveReals} :
  CoeffNormSound (CR := CR) (E := cx) (Bt := cball) (C := GQ).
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
  - intros w w0 c0 n. set (c := mkGQ (gre c0 * (1 # n)) (gim c0 * (1 # n))).
    assert (En : Qeq (Qabs (gre c) + Qabs (gim c)) ((Qabs (gre c0) + Qabs (gim c0)) * (1 # n))).
    { unfold c. cbn [gre gim]. rewrite !Qabs_Qmult. change (Qabs (1 # n)) with (1 # n)%Q. ring. }
    assert (X : rounded (CR := CR) (E := cx) (Bt := cball) 8 w (CB (rnd w (gre c)) (rnd w (gim c)) 1) (Qabs (gre c) + Qabs (gim c)) 0).
    { pose proof (Qabs_nonneg (gre c)). pose proof (Qabs_nonneg (gim c)).
      pose proof (rnd_abs w w0 (gre c)) as R1. pose proof (rnd_abs w w0 (gim c)) as R2. pose proof (ulp_p w w0) as Up.
      set (p := inject_Z (Z.shiftl 1 w)) in *. set (a := Qabs (gre c)) in *. set (b := Qabs (gim c)) in *.
      assert (0 <= (a + b) * ulp w)%Q by (apply Qmult_le_0_compat; [lra|discriminate]). assert (0 < ulp w)%Q by reflexivity.
      unfold rounded. rewrite complex_bounded_by. cbn [ce].
      rewrite !(size_ulp w). change (inject_Z (2 * 1)) with 2%Q. unfold cn. cbn [cr ci]. rewrite !inject_Z_plus. change (inject_Z 1) with 1%Q.
      split; [discriminate|]. split; [|lra].
      assert (T : ((inject_Z (Z.abs (rnd w (gre c))) + inject_Z (Z.abs (rnd w (gim c)))) * ulp w <= ((a + b) * p + 1) * ulp w)%Q)
        by (apply Qmult_le_compat_r; lra).
      assert (Eu : Qeq (((a + b) * p + 1) * ulp w)%Q ((a + b) * (ulp w * p) + ulp w)%Q) by ring. rewrite Up in Eu.
      lra. }
    apply (rounded_weaken 8 _ _ _ _ _ _ ltac:(discriminate) X); [rewrite En|]; apply Qle_refl.
Qed.

Corollary solver_reaches_complex {d} {ivp : APIVP (C := GQ) (d := S d)} {Nmax : nat}
  (D : ivp_data (E := @cx BRealConstructive) ivp Nmax) (HN : (1 <= Nmax)%nat)
  (Y : BR -> @tuple (S d) (@cx BRealConstructive)) (T : Q) :
  ivp_solution (poly_field (pE (E := @cx BRealConstructive) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q T) Y ->
  exists w0 k0, forall wmax k, (w0 <= wmax)%Z -> (k0 <= k)%nat -> (T <= time (snd (choose_steps (Bt := cball) D T k wmax)))%Q.
Proof. exact (solver_reaches (CR := BRealConstructive) (Bt := cball) D HN Y T). Qed.
