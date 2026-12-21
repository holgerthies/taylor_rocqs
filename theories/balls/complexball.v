(* Complex balls: the center (cr + i ci) 2^-w with l1 radius ce 2^-w at working precision w,
   an instance of the balls over a normed algebra (algebraball.v) for the complex numbers
   with the l1 norm (complex.v).  The product rounds both components of the center down
   and adds their rounding error 2 2^-w to the radius; the action of a real ball is the
   product with the complex ball of radius e on the real axis. *)
From Stdlib Require Import ZArith QArith Qround Qabs Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean normedspace normedalgebra complex ball algebraball.

Record cball := CB { cr : Z; ci : Z; ce : Z }.

#[global] Instance cball_setoid : Setoid cball.
Proof. exists (@eq cball). split; auto. intros a b c -> ->; auto. Defined.

Section COps.
Open Scope Z_scope.
Variable w : Z.

(* the l1 norm of the center, times 2^w *)
Definition cn a := Z.abs (cr a) + Z.abs (ci a).
Definition cb_zero := CB 0 0 0.
Definition cb_one := CB (Z.shiftl 1 w) 0 0.
Definition cb_add a b := CB (cr a + cr b) (ci a + ci b) (ce a + ce b).
Definition cb_opp a := CB (- cr a) (- ci a) (ce a).
Definition cb_mul a b :=
  CB (shr w (cr a * cr b - ci a * ci b)) (shr w (cr a * ci b + ci a * cr b))
     (shr_up w (cn a * ce b + cn b * ce a + ce a * ce b) + 2).
(* a real ball as a complex ball on the real axis *)
Definition cb_real (c : ball) := CB (m c) 0 (e c).
Definition cb_act (c : ball) a := cb_mul (cb_real c) a.
Definition cb_norm a := B (cn a) (ce a).
Definition cb_widen a r := CB (cr a) (ci a) (ce a + r).
End COps.

#[global] Instance complex_ball_ops : BallOps cball := {|
  bt_setoid := cball_setoid;
  bt_zero := fun _ => cb_zero; bt_one := cb_one; bt_add := fun _ => cb_add; bt_mul := cb_mul;
  bt_opp := fun _ => cb_opp; bt_act := cb_act; bt_norm := fun _ => cb_norm; bt_widen := fun _ => cb_widen |}.

(* rounding facts in Q *)
Section CRounding.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let P := Z.to_pos (Z.shiftl 1 w).
Local Open Scope Q_scope.

Lemma Pq : Zpos P = Z.shiftl 1 w.
Proof. apply (P_spec w w0). Qed.

Lemma Qmake_add a b : Qeq ((a + b)%Z # P) ((a # P) + (b # P)).
Proof. unfold Qeq, QArith_base.Qplus. simpl. rewrite ?Pos2Z.inj_mul. ring. Qed.

Lemma Qmake_mul a b : Qeq ((a # P) * (b # P)) ((a * b)%Z # (P * P)).
Proof. reflexivity. Qed.

Lemma Qmake_abs a : Qeq (Qabs (a # P)) (Z.abs a # P).
Proof. reflexivity. Qed.

(* 0 <= X 2^-2w - shr X 2^-w <= 2^-w *)
Lemma shr_round X : 0 <= (X # (P * P)) - (shr w X # P) <= 1 # P.
Proof.
  pose proof (shr_spec w w0 X) as [S1 S2]. pose proof Pq as Hp.
  set (s := shr w X) in *. set (p := Z.shiftl 1 w) in *.
  unfold QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp. simpl. rewrite ?Pos2Z.inj_mul, Hp. split; nia.
Qed.

Lemma shr_round_abs X : Qabs ((X # (P * P)) - (shr w X # P)) <= 1 # P.
Proof. destruct (shr_round X). rewrite Qabs_pos; auto. Qed.

(* Y 2^-2w <= shr_up Y 2^-w *)
Lemma shr_up_round Y : (Y # (P * P)) <= (shr_up w Y # P).
Proof.
  pose proof (shr_up_spec w w0 Y) as U. pose proof Pq as Hp.
  unfold QArith_base.Qle. simpl. rewrite ?Pos2Z.inj_mul, Hp. nia.
Qed.
End CRounding.

(* x lies in the complex ball b: |x - center| <= radius in the l1 norm *)
Section CSound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).
Add Ring CxRing : (ComRingTheory (A := cx)).
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let P := Z.to_pos (Z.shiftl 1%Z w).

Lemma cnorm_add (x y : cx) : `|x + y| <= `|x| + `|y|.
Proof. exact (norm_triangle x y). Qed.

Definition ccenter (b : cball) : cx := Cx (inject_Q (cr b # P)) (inject_Q (ci b # P)).
Definition inbC (x : cx) (b : cball) := (0 <= ce b)%Z /\ `|x - ccenter b| <= inject_Q (ce b # P).

Lemma Qmake_nonneg a : (0 <= a)%Z -> 0 <= (inject_Q (a # P) : R).
Proof. intros Ha. apply inject_Q_nonneg. unfold QArith_base.Qle. simpl. lia. Qed.

Lemma inject_Q_add_P a b : inject_Q (a # P) + inject_Q (b # P) == (inject_Q ((a + b)%Z # P) : R).
Proof. rewrite <- Qplus. apply injectQ_proper. symmetry. apply (Qmake_add w). Qed.

Lemma norm_center b : `|ccenter b| == inject_Q (cn b # P).
Proof.
  change (abs (inject_Q (cr b # P)) + abs (inject_Q (ci b # P)) == inject_Q (cn b # P)).
  rewrite !abs_inject_Q, <- Qplus. apply injectQ_proper. unfold cn.
  change (Qeq (Qabs (cr b # P) + Qabs (ci b # P)) ((Z.abs (cr b) + Z.abs (ci b))%Z # P)).
  unfold Qeq. simpl. rewrite ?Pos2Z.inj_mul. ring.
Qed.

Lemma inbC_proper x x' b : x == x' -> inbC x b -> inbC x' b.
Proof. intros E [H N]. split; auto. rewrite <- E. exact N. Qed.

Lemma inbC_zero : inbC 0 cb_zero.
Proof.
  split; [simpl; lia|]. assert (Z : 0 - ccenter cb_zero == 0).
  { split; cbn [re im minus add opp zero one cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_zero cr ci];
      rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity; rewrite Q0; ring. }
  rewrite Z. cbn [norm cx_normed_space cnorm re im zero cx_rawRing].
  assert (N : abs (0 : R) + abs 0 == inject_Q 0%Q) by (rewrite <- (Q0 : inject_Q 0%Q == (0 : R)), abs_inject_Q, <- Qplus; reflexivity).
  apply (le_proper _ _ N _ _ (reflexivity _)). apply Qle. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma inbC_one : inbC 1 (cb_one w).
Proof.
  split; [simpl; lia|]. assert (Z : 1 - ccenter (cb_one w) == 0).
  { pose proof (Pq w w0) as Hp. fold P in Hp.
    split; cbn [re im minus add opp zero one cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_one cr ci].
    - rewrite (injectQ_proper (Z.shiftl 1 w # P) 1%Q) by (change (Qeq (Z.shiftl 1%Z w # P) 1%Q); unfold Qeq; cbn [Qnum Qden]; rewrite Hp; lia). rewrite Q1; ring.
    - rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity; rewrite Q0; ring. }
  rewrite Z. cbn [norm cx_normed_space cnorm re im zero cx_rawRing].
  assert (N : abs (0 : R) + abs 0 == inject_Q 0%Q) by (rewrite <- (Q0 : inject_Q 0%Q == (0 : R)), abs_inject_Q, <- Qplus; reflexivity).
  apply (le_proper _ _ N _ _ (reflexivity _)). apply Qle. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma ccenter_add a b : ccenter (cb_add a b) == ccenter a + ccenter b.
Proof.
  split; cbn [re im add cx_rawRing ccenter cb_add cr ci]; symmetry; apply inject_Q_add_P.
Qed.

Lemma inbC_add x y a b : inbC x a -> inbC y b -> inbC (x + y) (cb_add a b).
Proof.
  intros [Ea Na] [Eb Nb]. split; [simpl; lia|].
  assert (Ex : x + y - ccenter (cb_add a b) == (x - ccenter a) + (y - ccenter b)) by (rewrite ccenter_add; ring).
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add (x - ccenter a) (y - ccenter b))).
  rewrite <- (inject_Q_add_P (ce a) (ce b)). apply le_le_plus_le; auto.
Qed.

Lemma inbC_mul x y a b : inbC x a -> inbC y b -> inbC (x * y) (cb_mul w a b).
Proof.
  intros [Ea Na] [Eb Nb]. split.
  { cbn [ce cb_mul]. pose proof (shr_up_spec w w0 (cn a * ce b + cn b * ce a + ce a * ce b)).
    destruct (P_spec w w0) as [_ Hp]. assert (0 <= cn a)%Z by (unfold cn; lia). assert (0 <= cn b)%Z by (unfold cn; lia). nia. }
  set (ca := ccenter a) in *. set (cb := ccenter b) in *.
  set (u := x - ca) in *. set (v := y - cb) in *. set (cm := ccenter (cb_mul w a b)).
  assert (Ex : x * y - cm == (u * v + ca * v + cb * u) + (ca * cb - cm)) by (unfold u, v; ring).
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add (u * v + ca * v + cb * u) (ca * cb - cm))).
  (* the exact part *)
  assert (Hu : `|u * v + ca * v + cb * u| <= inject_Q (ce a # P) * inject_Q (ce b # P) +
      inject_Q (cn a # P) * inject_Q (ce b # P) + inject_Q (cn b # P) * inject_Q (ce a # P)).
  { apply (le_trans _ _ _ (cnorm_add (u * v + ca * v) (cb * u))). apply le_le_plus_le;
      [apply (le_trans _ _ _ (cnorm_add (u * v) (ca * v))); apply le_le_plus_le|].
    - apply (le_trans _ _ _ (norm_mul u v)). apply mul_le_le_compat_pos; auto; apply norm_nonneg.
    - apply (le_trans _ _ _ (norm_mul ca v)). unfold ca. rewrite norm_center.
      apply mul_le_compat_pos; auto. apply Qmake_nonneg. unfold cn. lia.
    - apply (le_trans _ _ _ (norm_mul cb u)). unfold cb. rewrite norm_center.
      apply mul_le_compat_pos; auto. apply Qmake_nonneg. unfold cn. lia. }
  (* the rounding of the center *)
  set (Xr := (cr a * cr b - ci a * ci b)%Z). set (Xi := (cr a * ci b + ci a * cr b)%Z).
  assert (Hr : `|ca * cb - cm| == inject_Q (Qabs ((Xr # (P * P)) - (shr w Xr # P)) + Qabs ((Xi # (P * P)) - (shr w Xi # P)))%Q).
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
  (* in Q *)
  pose proof (shr_round_abs w w0 Xr) as R1. pose proof (shr_round_abs w w0 Xi) as R2. fold P in R1, R2.
  set (Y := (cn a * ce b + cn b * ce a + ce a * ce b)%Z).
  pose proof (shr_up_round w w0 Y) as U. fold P in U.
  assert (EY : Qeq ((ce a # P) * (ce b # P) + (cn a # P) * (ce b # P) + (cn b # P) * (ce a # P))%Q (Y # (P * P))%Q)
    by (unfold Qeq, Y; simpl; rewrite ?Pos2Z.inj_mul; ring).
  assert (E2 : Qeq ((shr_up w Y + 2)%Z # P)%Q ((shr_up w Y # P) + (1 # P) + (1 # P))%Q)
    by (unfold Qeq; simpl; rewrite ?Pos2Z.inj_mul; ring).
  cbn [ce cb_mul]. fold Y. rewrite E2. rewrite EY. lra.
Qed.

(* a real in a real ball lies on the real axis of the complex ball *)
Lemma inbC_real c cb : inb w c cb -> inbC (Cx c 0) (cb_real cb).
Proof.
  intros [E N]. split; [exact E|]. cbn [norm cx_normed_space cnorm re im minus add opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cb_real cr ci ce].
  assert (Z0 : abs (0 + - inject_Q (0%Z # P)) == (0 : R)).
  { rewrite (injectQ_proper (0%Z # P) 0%Q) by reflexivity. rewrite (Q0 : inject_Q 0%Q == (0 : R)).
    setoid_replace (0 + - (0 : R)) with (inject_Q 0%Q : R) by (rewrite (Q0 : inject_Q 0%Q == (0 : R)); ring).
    rewrite abs_inject_Q. exact (Q0 : inject_Q (Qabs 0%Q) == (0 : R)). }
  unfold cnorm; cbn [re im]. rewrite Z0. setoid_replace (abs (c + - inject_Q (m cb # P)) + 0) with (abs (c - inject_Q (m cb # P))) by (unfold minus; ring).
  exact N.
Qed.

Lemma inbC_act c x cb b : inb w c cb -> inbC x b -> inbC (vscale c x) (cb_act w cb b).
Proof.
  intros Hc Hx. apply (inbC_proper (Cx c 0 * x)).
  - split; cbn [re im mul add zero cx_rawRing vscale cx_vector_space cx_scale]; ring.
  - apply inbC_mul; auto. apply inbC_real, Hc.
Qed.

Lemma inbC_norm x b : inbC x b -> upb w `|x| (cb_norm b).
Proof.
  intros [E N]. unfold upb. cbn [m e cb_norm].
  assert (Ex : x == (x - ccenter b) + ccenter b) by ring.
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add _ _)). rewrite norm_center.
  rewrite (injectQ_proper _ _ (Qmake_add w _ _)), Qplus. rewrite addC.
  apply le_le_plus_le; [apply le_refl|]. exact N.
Qed.

Lemma inbC_widen x x' b r : inbC x b -> `|vsub x' x| <= inject_Q (r # P) -> (0 <= r)%Z -> inbC x' (cb_widen b r).
Proof.
  intros [E N] D Hr. split; [simpl; lia|].
  change (ccenter (cb_widen b r)) with (ccenter b). assert (Ex : x' - ccenter b == (x' - x) + (x - ccenter b)) by ring.
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add _ _)). cbn [ce cb_widen].
  rewrite (injectQ_proper ((ce b + r)%Z # P) ((ce b # P) + (r # P))%Q (Qmake_add w (ce b) r)), Qplus, addC.
  apply le_le_plus_le; [exact N|exact D].
Qed.

Lemma cnorm_sym (x y : cx) : `|x - y| == `|y - x|.
Proof. exact (norm_vsub_sym x y). Qed.

(* the norm of the center is at most the norm of a point plus the radius *)
Lemma inbC_size x b : inbC x b -> (0 <= ce b)%Z /\ inject_Q (cn b # P) <= `|x| + inject_Q (ce b # P).
Proof.
  intros [E N]. split; [exact E|]. rewrite <- norm_center.
  assert (Ex : ccenter b == x + (ccenter b - x)) by ring.
  rewrite Ex. apply (le_trans _ _ _ (cnorm_add _ _)). apply le_le_plus_le; [apply le_refl|].
  rewrite cnorm_sym. exact N.
Qed.

(* a complex number whose parts lie in real balls *)
Lemma inbC_parts x a b : inb w (re x) a -> inb w (im x) b -> inbC x (CB (m a) (m b) (e a + e b)).
Proof.
  intros [Ea Na] [Eb Nb]. split; [simpl; lia|].
  cbn [norm cx_normed_space cnorm re im minus add opp cx_rawRing cx_rawRingWithOpp cx_opp ccenter cr ci ce].
  rewrite (injectQ_proper ((e a + e b)%Z # P) ((e a # P) + (e b # P))%Q (Qmake_add w (e a) (e b))), Qplus.
  apply le_le_plus_le; [exact Na|exact Nb].
Qed.
End CSound.

Section CBallSound.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

#[global] Instance complex_ball_sound : BallSound (E := cx) (Bt := cball).
Proof.
  refine {| inbE := inbC |}.
  - intros w x x' b. apply inbC_proper.
  - intros w W. apply inbC_zero; auto.
  - intros w W. apply inbC_one; auto.
  - intros w x y a b W. apply inbC_add; auto.
  - intros w x y a b W. apply inbC_mul; auto.
  - intros w c x cb b W. apply inbC_act; auto.
  - intros w x b W. apply inbC_norm; auto.
  - intros w x x' b r W. apply inbC_widen; auto.
Defined.
End CBallSound.
