(*
   Complex balls

   Definitions:
     cball, CB x y e == the ball with center (x + i y) 2^-w and radius e 2^-w in the l1
         norm, at the working precision w
     cb_add, cb_mul, cb_act, cb_norm == the operations on complex balls
     inbC w z b == the complex number z lies in b

   Instances:
     complex_ball_ops, complex_ball_sound == complex balls as balls over the normed
         algebra of complex numbers (ball.v)
     complex_rounding == their rounding errors are bounded (rounding.v)
*)
From Stdlib Require Import ZArith QArith Qround Qabs Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers normedspace complex ball rounding.

(** * Complex balls *)
Record cball := CB { cr : Z; ci : Z; ce : Z }.

#[global] Instance cball_setoid : Setoid cball.
Proof. exists (@eq cball). split; auto. intros a b c -> ->; auto. Defined.

Section COps.
Open Scope Z_scope.
Variable w : Z.

Definition cn a := Z.abs (cr a) + Z.abs (ci a).
Definition cb_zero := CB 0 0 0.
Definition cb_one := CB (Z.shiftl 1 w) 0 0.
Definition cb_add a b := CB (cr a + cr b) (ci a + ci b) (ce a + ce b).
Definition cb_mul a b :=
  CB (shr w (cr a * cr b - ci a * ci b)) (shr w (cr a * ci b + ci a * cr b))
     (shr_up w (cn a * ce b + cn b * ce a + ce a * ce b) + 2).
Definition cb_real (c : ball) := CB (m c) 0 (e c).
Definition cb_act (c : ball) a := cb_mul (cb_real c) a.
Definition cb_norm a := B (cn a) (ce a).
Definition cb_widen a r := CB (cr a) (ci a) (ce a + r).
End COps.

#[global] Instance complex_ball_ops : BallOps cball := {|
  bt_setoid := cball_setoid;
  bt_zero := fun _ => cb_zero; bt_one := cb_one; bt_add := fun _ => cb_add; bt_mul := cb_mul;
  bt_act := cb_act; bt_norm := fun _ => cb_norm; bt_widen := fun _ => cb_widen;
  bt_diam := fun w b => ((2 * ce b)%Z # Z.to_pos (Z.shiftl 1 w))%Q;
  bt_err := fun w k q n => ulps w (qpow 2 k * (2 * qpow q n)); bt_err_ulps w k q n := eq_refl |}.

Section CSound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).
Add Ring CxRing : (ComRingTheory (A := cx)).
#[local] Obligation Tactic := idtac.

Section Containment.
Variable w : Z.
Local Abbreviation P := (Z.to_pos (Z.shiftl 1%Z w)).

Definition ccenter (b : cball) : cx := Cx (inject_Q (cr b # P)) (inject_Q (ci b # P)).
Definition inbC (x : cx) (b : cball) := (0 <= ce b)%Z /\ `|(x - ccenter b)%alg| <= inject_Q (ce b # P).
End Containment.

(* the proof obligations are proved below, after the lemmas on the operations *)
#[global] Program Instance complex_ball_sound : BallSound (E := cx) (Bt := cball) := {|
  inbE := inbC |}.

Section CRounding.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let P := Z.to_pos (Z.shiftl 1 w).
Local Open Scope Q_scope.

Lemma Pq : Zpos P = Z.shiftl 1 w.
Proof. apply (P_spec w w0). Qed.

Lemma Qmake_add a b : Qeq ((a + b)%Z # P) ((a # P) + (b # P)).
Proof. unfold Qeq, QArith_base.Qplus. simpl. rewrite ?Pos2Z.inj_mul. ring. Qed.

Lemma shr_round X : 0 <= (X # (P * P)) - (shr w X # P) <= 1 # P.
Proof.
  pose proof (shr_spec w w0 X) as [S1 S2]. pose proof Pq as Hp.
  set (s := shr w X) in *. set (p := Z.shiftl 1 w) in *.
  unfold QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp. simpl. rewrite ?Pos2Z.inj_mul, Hp. split; nia.
Qed.

Lemma shr_round_abs X : Qabs ((X # (P * P)) - (shr w X # P)) <= 1 # P.
Proof. destruct (shr_round X). rewrite Qabs_pos; auto. Qed.

Lemma shr_up_round Y : (Y # (P * P)) <= (shr_up w Y # P).
Proof.
  pose proof (shr_up_spec w w0 Y) as U. pose proof Pq as Hp.
  unfold QArith_base.Qle. simpl. rewrite ?Pos2Z.inj_mul, Hp. nia.
Qed.
End CRounding.

Section Lemmas.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Local Abbreviation P := (Z.to_pos (Z.shiftl 1%Z w)).

Lemma cnorm_add (x y : cx) : `|(x + y)%alg| <= `|x| + `|y|.
Proof. exact (norm_triangle x y). Qed.

Lemma Qmake_nonneg a : (0 <= a)%Z -> 0 <= (inject_Q (a # P) : R).
Proof. intros Ha. apply inject_Q_nonneg. unfold QArith_base.Qle. simpl. lia. Qed.

Lemma inject_Q_add_P a b : inject_Q (a # P) + inject_Q (b # P) == (inject_Q ((a + b)%Z # P) : R).
Proof. rewrite <- Qplus. apply injectQ_proper. symmetry. apply (Qmake_add w). Qed.

Lemma norm_center b : `|ccenter w b| == inject_Q (cn b # P).
Proof.
  change (abs (inject_Q (cr b # P)) + abs (inject_Q (ci b # P)) == inject_Q (cn b # P)).
  rewrite !abs_inject_Q, <- Qplus. apply injectQ_proper. unfold cn.
  change (Qeq (Qabs (cr b # P) + Qabs (ci b # P)) ((Z.abs (cr b) + Z.abs (ci b))%Z # P)).
  unfold Qeq. simpl. rewrite ?Pos2Z.inj_mul. ring.
Qed.

Lemma inbC_proper x x' b : x == x' -> inbC w x b -> inbC w x' b.
Proof. intros E [H N]. split; auto. rewrite <- E. exact N. Qed.

Lemma inbC_zero : inbC w 0 cb_zero.
Proof.
  split; [simpl; lia|]. assert (Z : 0 - ccenter w cb_zero == 0).
  { split; cbn [re im minus add opp zero one cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_zero cr ci];
      rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity; rewrite Q0; ring. }
  rewrite Z. cbn [norm cx_normed_space cnorm re im zero cx_rawRing].
  assert (N : abs (0 : R) + abs 0 == inject_Q 0%Q) by (rewrite <- (Q0 : inject_Q 0%Q == (0 : R)), abs_inject_Q, <- Qplus; reflexivity).
  apply (le_proper _ _ N _ _ (reflexivity _)). apply Qle. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma inbC_one : inbC w 1 (cb_one w).
Proof.
  split; [simpl; lia|]. assert (Z : 1 - ccenter w (cb_one w) == 0).
  { pose proof (Pq w w0) as Hp.
    split; cbn [re im minus add opp zero one cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_one cr ci].
    - rewrite (injectQ_proper (Z.shiftl 1 w # P) 1%Q) by (change (Qeq (Z.shiftl 1%Z w # P) 1%Q); unfold Qeq; cbn [Qnum Qden]; rewrite Hp; lia). rewrite Q1; ring.
    - rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity; rewrite Q0; ring. }
  rewrite Z. cbn [norm cx_normed_space cnorm re im zero cx_rawRing].
  assert (N : abs (0 : R) + abs 0 == inject_Q 0%Q) by (rewrite <- (Q0 : inject_Q 0%Q == (0 : R)), abs_inject_Q, <- Qplus; reflexivity).
  apply (le_proper _ _ N _ _ (reflexivity _)). apply Qle. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma ccenter_add a b : ccenter w (cb_add a b) == ccenter w a + ccenter w b.
Proof.
  split; cbn [re im add cx_rawRing ccenter cb_add cr ci]; symmetry; apply inject_Q_add_P.
Qed.

Lemma inbC_add x y a b : inbC w x a -> inbC w y b -> inbC w (x + y) (cb_add a b).
Proof.
  intros [Ea Na] [Eb Nb]. split; [simpl; lia|].
  assert (Ex : x + y - ccenter w (cb_add a b) == (x - ccenter w a) + (y - ccenter w b)) by (rewrite ccenter_add; ring).
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add (x - ccenter w a) (y - ccenter w b))).
  rewrite <- (inject_Q_add_P (ce a) (ce b)). apply le_le_plus_le; auto.
Qed.

Lemma inbC_mul x y a b : inbC w x a -> inbC w y b -> inbC w (x * y) (cb_mul w a b).
Proof.
  intros [Ea Na] [Eb Nb]. split.
  { cbn [ce cb_mul]. pose proof (shr_up_spec w w0 (cn a * ce b + cn b * ce a + ce a * ce b)).
    destruct (P_spec w w0) as [_ Hp]. assert (0 <= cn a)%Z by (unfold cn; lia). assert (0 <= cn b)%Z by (unfold cn; lia). nia. }
  set (ca := ccenter w a) in *. set (cb := ccenter w b) in *.
  set (u := x - ca) in *. set (v := y - cb) in *. set (cm := ccenter w (cb_mul w a b)).
  assert (Ex : x * y - cm == (u * v + ca * v + cb * u) + (ca * cb - cm)) by (unfold u, v; ring).
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add (u * v + ca * v + cb * u) (ca * cb - cm))).
  assert (Hu : `|(u * v + ca * v + cb * u)%alg| <= inject_Q (ce a # P) * inject_Q (ce b # P) +
      inject_Q (cn a # P) * inject_Q (ce b # P) + inject_Q (cn b # P) * inject_Q (ce a # P)).
  { apply (le_trans _ _ _ (cnorm_add (u * v + ca * v) (cb * u))). apply le_le_plus_le;
      [apply (le_trans _ _ _ (cnorm_add (u * v) (ca * v))); apply le_le_plus_le|].
    - apply (le_trans _ _ _ (norm_mul u v)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
    - apply (le_trans _ _ _ (norm_mul ca v)). unfold ca. rewrite norm_center.
      apply mul_le_compat_pos; auto. apply Qmake_nonneg. unfold cn. lia.
    - apply (le_trans _ _ _ (norm_mul cb u)). unfold cb. rewrite norm_center.
      apply mul_le_compat_pos; auto. apply Qmake_nonneg. unfold cn. lia. }
  set (Xr := (cr a * cr b - ci a * ci b)%Z). set (Xi := (cr a * ci b + ci a * cr b)%Z).
  assert (Hr : `|(ca * cb - cm)%alg| == inject_Q (Qabs ((Xr # (P * P)) - (shr w Xr # P)) + Qabs ((Xi # (P * P)) - (shr w Xi # P)))%Q).
  { cbn [norm cx_normed_space cnorm].
    rewrite Qplus, <- !abs_inject_Q. apply add_proper; apply abs_proper.
    - assert (Q1 : Qeq ((Xr # (P * P)) - (shr w Xr # P))%Q ((cr a # P) * (cr b # P) - (ci a # P) * (ci b # P) - (shr w Xr # P))%Q)
        by (unfold Qeq, Xr; simpl; rewrite ?Pos2Z.inj_mul; ring).
      rewrite (injectQ_proper _ _ Q1), !inject_Q_minus, !Qmult.
      cbn [re im minus add mul opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_mul cr ci] in *. unfold ca, cb, cm. cbn [ccenter cb_mul cr ci re im]. unfold Xr. ring.
    - assert (Q2 : Qeq ((Xi # (P * P)) - (shr w Xi # P))%Q ((cr a # P) * (ci b # P) + (ci a # P) * (cr b # P) - (shr w Xi # P))%Q)
        by (unfold Qeq, Xi; simpl; rewrite ?Pos2Z.inj_mul; ring).
      rewrite (injectQ_proper _ _ Q2), !inject_Q_minus, Qplus, !Qmult.
      cbn [re im minus add mul opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_mul cr ci] in *. unfold ca, cb, cm. cbn [ccenter cb_mul cr ci re im]. unfold Xi. ring. }
  rewrite Hr. eapply le_trans; [apply le_le_plus_le; [exact Hu|apply le_refl]|].
  rewrite <- !Qmult, <- !Qplus. apply Qle.
  pose proof (shr_round_abs w w0 Xr) as R1. pose proof (shr_round_abs w w0 Xi) as R2.
  set (Y := (cn a * ce b + cn b * ce a + ce a * ce b)%Z).
  pose proof (shr_up_round w w0 Y) as U.
  assert (EY : Qeq ((ce a # P) * (ce b # P) + (cn a # P) * (ce b # P) + (cn b # P) * (ce a # P))%Q (Y # (P * P))%Q)
    by (unfold Qeq, Y; simpl; rewrite ?Pos2Z.inj_mul; ring).
  assert (E2 : Qeq ((shr_up w Y + 2)%Z # P)%Q ((shr_up w Y # P) + (1 # P) + (1 # P))%Q)
    by (unfold Qeq; simpl; rewrite ?Pos2Z.inj_mul; ring).
  cbn [ce cb_mul]. fold Y. rewrite E2. rewrite EY. lra.
Qed.

Lemma inbC_real c cb : inb w c cb -> inbC w (Cx c 0) (cb_real cb).
Proof.
  intros [E N]. split; [exact E|]. cbn [norm cx_normed_space cnorm re im minus add opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_real cr ci ce].
  assert (Z0 : abs (0 + - inject_Q (0%Z # P)) == (0 : R)).
  { rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity. rewrite (Q0 : inject_Q 0%Q == (0 : R)).
    setoid_replace (0 + - (0 : R)) with (inject_Q 0%Q : R) by (rewrite (Q0 : inject_Q 0%Q == (0 : R)); ring).
    rewrite abs_inject_Q. exact (Q0 : inject_Q (Qabs 0%Q) == (0 : R)). }
  unfold cnorm; cbn [re im]. rewrite Z0. setoid_replace (abs (c + - inject_Q (m cb # P)) + 0) with (abs (c - inject_Q (m cb # P))) by (unfold minus; ring).
  exact N.
Qed.

Lemma inbC_act c x cb b : inb w c cb -> inbC w x b -> inbC w (c *: x)%V (cb_act w cb b).
Proof.
  intros Hc Hx. apply (inbC_proper (Cx c 0 * x)).
  - split; cbn [re im mul add zero cx_rawRing vscale cx_vector_space cx_scale]; ring.
  - apply inbC_mul; auto. apply inbC_real, Hc.
Qed.

Lemma inbC_norm x b : inbC w x b -> upb w `|x| (cb_norm b).
Proof.
  intros [E N]. unfold upb. cbn [m e cb_norm].
  assert (Ex : x == (x - ccenter w b) + ccenter w b) by ring.
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add _ _)). rewrite norm_center.
  rewrite (injectQ_proper _ _ (Qmake_add w _ _)), Qplus. rewrite addC.
  apply le_le_plus_le; [apply le_refl|]. exact N.
Qed.

Lemma inbC_widen x x' b r : inbC w x b -> `|x' - x| <= inject_Q (r # P) -> (0 <= r)%Z -> inbC w x' (cb_widen b r).
Proof.
  intros [E N] D Hr. split; [simpl; lia|].
  change (ccenter w (cb_widen b r)) with (ccenter w b). assert (Ex : x' - ccenter w b == (x' - x) + (x - ccenter w b)) by ring.
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add _ _)). cbn [ce cb_widen].
  rewrite (injectQ_proper ((ce b + r)%Z # P) ((ce b # P) + (r # P))%Q (Qmake_add w (ce b) r)), Qplus, addC.
  apply le_le_plus_le; [exact N|exact D].
Qed.

Lemma inbC_diam x y b : inbC w x b -> inbC w y b -> `|(x - y)%alg| <= inject_Q ((2 * ce b)%Z # P).
Proof.
  intros [_ Nx] [_ Ny]. assert (Ex : x - y == (x - ccenter w b) + (ccenter w b - y)) by ring.
  assert (S : `|(ccenter w b - y)%alg| == `|(y - ccenter w b)%alg|) by exact (norm_vsub_sym (ccenter w b) y).
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add _ _)). rewrite S. apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ Nx Ny)).
  rewrite inject_Q_add_P. replace (2 * ce b)%Z with (ce b + ce b)%Z by lia. apply le_refl.
Qed.

Lemma inbC_parts x a b : inb w (re x) a -> inb w (im x) b -> inbC w x (CB (m a) (m b) (e a + e b)).
Proof.
  intros [Ea Na] [Eb Nb]. split; [simpl; lia|].
  cbn [norm cx_normed_space cnorm re im minus add opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cr ci ce].
  rewrite (injectQ_proper ((e a + e b)%Z # P) ((e a # P) + (e b # P))%Q (Qmake_add w (e a) (e b))), Qplus.
  apply le_le_plus_le; [exact Na|exact Nb].
Qed.
End Lemmas.

Next Obligation. intros w x x' b. apply inbC_proper. Qed.
Next Obligation. intros w W. apply inbC_zero; auto. Qed.
Next Obligation. intros w W. apply inbC_one; auto. Qed.
Next Obligation. intros w x y a b W. apply inbC_add; auto. Qed.
Next Obligation. intros w x y a b W. apply inbC_mul; auto. Qed.
Next Obligation. intros w c x cb b W. apply inbC_act; auto. Qed.
Next Obligation. intros w x b W. apply inbC_norm; auto. Qed.
Next Obligation. intros w x x' b r W. apply inbC_widen; auto. Qed.
Next Obligation. intros w x y b W. apply inbC_diam; auto. Qed.
End CSound.

(** * The rounding errors *)
Section CRoundingBounds.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RRing : (ComRingTheory (A := CRcarrier CR)).
Local Notation bounded_by := (bounded_by (CR := CR) (E := cx) (Bt := cball)).
Local Notation rounded := (rounded (CR := CR) (E := cx) (Bt := cball)).

Lemma cn_nonneg a : (0 <= cn a)%Z.
Proof. unfold cn. lia. Qed.

Lemma cn_mul_Z a b : (Z.abs (cr a * cr b - ci a * ci b) + Z.abs (cr a * ci b + ci a * cr b) <= cn a * cn b)%Z.
Proof.
  unfold cn.
  pose proof (Z.abs_triangle (cr a * cr b) (- (ci a * ci b))) as H1. pose proof (Z.abs_triangle (cr a * ci b) (ci a * cr b)) as H2.
  rewrite Z.abs_opp, !Z.abs_mul in H1. rewrite !Z.abs_mul in H2.
  replace (cr a * cr b + - (ci a * ci b))%Z with (cr a * cr b - ci a * ci b)%Z in H1 by ring.
  set (A := Z.abs (cr a)) in *. set (B := Z.abs (ci a)) in *. set (C := Z.abs (cr b)) in *. set (D := Z.abs (ci b)) in *.
  replace ((A + B) * (C + D))%Z with (A * C + B * D + (A * D + B * C))%Z by ring. lia.
Qed.

Lemma complex_bounded_by w b c d :
  bounded_by w b c d <-> (0 <= ce b)%Z /\ ((cn b + ce b)%Z # Z.to_pos (Z.shiftl 1 w) <= c)%Q /\
    ((2 * ce b)%Z # Z.to_pos (Z.shiftl 1 w) <= d)%Q.
Proof.
  unfold rounding.bounded_by. cbn [bt_diam complex_ball_ops inbE complex_ball_sound]. set (P := Z.to_pos (Z.shiftl 1 w)). split.
  - intros [c0 [Hc [W0 Hd]]]. apply (size_nonneg_inv w) in W0. assert (E0 : (0 <= ce b)%Z) by lia.
    split; [exact E0|]. split; [|exact Hd].
    set (s := if Z.leb 0 (cr b) then ce b else (- ce b)%Z). set (z := CB (cr b + s) (ci b) (ce b)).
    assert (Hz : inbC w (ccenter w z) b).
    { split; [exact E0|]. fold P.
      assert (Ez : ccenter w z - ccenter w b == ccenter w (CB s 0 0)).
      { pose proof (inject_Q_add_P (CR := CR) w (cr b) s) as A. fold P in A.
        unfold z. split; cbn [re im minus add opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cr ci]; fold P.
        - rewrite <- A. ring.
        - rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity. rewrite Q0. ring. }
      rewrite Ez, norm_center. apply archimedean.Qle, size_le. unfold cn, s. cbn [cr ci]. destruct (Z.leb 0 (cr b)); lia. }
    specialize (Hc _ Hz). rewrite norm_center in Hc. apply (Qle_of (R := CR)) in Hc.
    replace (cn b + ce b)%Z with (cn z) by (unfold cn, z, s; cbn [cr ci]; destruct (Z.leb_spec 0 (cr b)); lia). exact Hc.
  - intros [E0 [Hs Hd]]. pose proof (cn_nonneg b). pose proof (size_nonneg w (cn b + ce b) ltac:(lia)) as S0. fold P in S0.
    split; [exact (Qle_trans _ _ _ S0 Hs)|]. split; [|split; [apply size_nonneg; lia|exact Hd]].
    intros x Hx. apply (le_trans _ _ _ (inbC_norm w x b Hx)). apply archimedean.Qle, Hs.
Qed.

Local Open Scope Q_scope.
Lemma cmul_rounded w a b c1 c2 d1 d2 : (0 <= w)%Z -> bounded_by w a c1 d1 -> bounded_by w b c2 d2 ->
  rounded 8 w (cb_mul w a b) (c1 * c2) (c1 * d2 + d1 * c2).
Proof.
  intros w0. rewrite !complex_bounded_by. intros [Ea [Sa Da]] [Eb [Sb Db]].
  pose proof (cn_nonneg a). pose proof (cn_nonneg b).
  assert (A0 : (0 <= cn a + ce a)%Z) by lia. assert (B0 : (0 <= cn b + ce b)%Z) by lia.
  pose proof (size_nonneg w _ A0). pose proof (size_nonneg w _ B0).
  pose proof (size_nonneg w (2 * ce a) ltac:(lia)). pose proof (size_nonneg w (2 * ce b) ltac:(lia)).
  apply (rounded_weaken _ _ _ (((cn a + ce a)%Z # Z.to_pos (Z.shiftl 1 w)) * ((cn b + ce b)%Z # Z.to_pos (Z.shiftl 1 w)))
    (((cn a + ce a)%Z # Z.to_pos (Z.shiftl 1 w)) * ((2 * ce b)%Z # Z.to_pos (Z.shiftl 1 w))
      + ((2 * ce a)%Z # Z.to_pos (Z.shiftl 1 w)) * ((cn b + ce b)%Z # Z.to_pos (Z.shiftl 1 w)))); [discriminate| | |].
  - set (X := (cn a * ce b + cn b * ce a + ce a * ce b)%Z). assert (X0 : (0 <= X)%Z) by (unfold X; nia).
    pose proof (shiftl_pos w w0). pose proof (shr_up_spec w w0 X). pose proof (shr_up_lt w w0 X).
    pose proof (shr_abs w w0 (cr a * cr b - ci a * ci b)) as S1. pose proof (shr_abs w w0 (cr a * ci b + ci a * cr b)) as S2.
    pose proof (cn_mul_Z a b).
    unfold rounding.rounded. rewrite complex_bounded_by. cbn [ce cb_mul]. fold X.
    split; [nia|]. apply (round_product w w0 _ _ _ _ _ _ A0 B0); [lia|lia| |].
    + unfold cn at 1. cbn [cr ci cb_mul]. unfold X in *. nia.
    + unfold X in *. nia.
  - apply Qmult_le_compat_nonneg; split; auto.
  - apply Qplus_le_compat; apply Qmult_le_compat_nonneg; split; auto.
Qed.

#[global] Instance complex_rounding : BoundedRounding (CR := CR) (E := cx) (Bt := cball).
Proof.
  refine {| bt_loss := 8 |}; cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen complex_ball_ops].
  - intros w w0. apply rounded_exact; [discriminate|]. apply complex_bounded_by. repeat split; discriminate.
  - intros w w0. apply rounded_exact; [discriminate|]. apply complex_bounded_by. split; [discriminate|]. split; [|discriminate].
    replace (cn (cb_one w) + ce (cb_one w))%Z with (Z.shiftl 1 w) by (unfold cn; cbn [cb_one cr ci ce]; pose proof (shiftl_pos w w0); lia).
    rewrite size_ulp, Qmult_comm, ulp_p by auto. apply Qle_refl.
  - intros w a b c1 c2 d1 d2 w0. rewrite !complex_bounded_by. intros [Ea [Sa Da]] [Eb [Sb Db]].
    apply rounded_exact; [discriminate|]. apply complex_bounded_by. cbn [cb_add ce]. split; [lia|]. split.
    + apply (Qle_trans _ (((cn a + ce a) + (cn b + ce b))%Z # Z.to_pos (Z.shiftl 1 w))); [|rewrite size_add; lra].
      apply size_le. unfold cn. cbn [cr ci cb_add]. lia.
    + rewrite Z.mul_add_distr_l, size_add. lra.
  - intros w a b c1 c2 d1 d2 w0. apply cmul_rounded, w0.
  - intros w a b c1 c2 d1 d2 w0 Ha Hb. apply (cmul_rounded w (cb_real a) b c1 c2 d1 d2 w0); [|exact Hb].
    rewrite real_bounded_by in Ha. apply complex_bounded_by.
    replace (cn (cb_real a)) with (Z.abs (m a)) by (unfold cn, cb_real; cbn [cr ci]; lia). exact Ha.
  - intros w b c d w0 Hb. apply rounded_exact; [discriminate|]. rewrite complex_bounded_by in Hb. apply real_bounded_by.
    unfold sup. cbn [cb_norm m e]. rewrite Z.abs_eq by apply cn_nonneg. exact Hb.
  - intros w b r c d w0 r0. rewrite complex_bounded_by. intros [Eb [Sb Db]].
    apply rounded_exact; [discriminate|]. apply complex_bounded_by. cbn [cb_widen ce]. split; [lia|].
    change (cn (cb_widen b r)) with (cn b).
    rewrite Z.add_assoc, Z.mul_add_distr_l, (size_add w _ r), (size_add w (2 * ce b)), (size_ulp w r), (size_ulp w (2 * r)), inject_Z_mult.
    change (inject_Z 2) with 2. split; lra.
Defined.
End CRoundingBounds.
