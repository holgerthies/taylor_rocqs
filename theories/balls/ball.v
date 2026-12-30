(*
   Fixed-point balls, and the interface of balls over a normed algebra

   Definitions:
     ball, B m e == the ball with center m 2^-w and radius e 2^-w, at the working
         precision w
     badd, bneg, bmul, babs, bmax == the operations on balls at precision w
     inb w x b == the real number x lies in the ball b
     upb w x b == x is at most the upper end of b
     BallOps Bt == the operations of a type of balls over a normed algebra E: ring
         operations, the action of a real ball, a real ball bounding the norm,
         enlarging the radius, a bound bt_diam w b for the diameter, and the truncation
         error bt_err of a step (ballstep.v) in units of 2^-w
     BallSound == the relation inbE w x b, that x : E lies in b, is preserved by the
         operations, and two points of b have distance at most bt_diam w b

   Instances:
     real_ball_ops, real_ball_sound == the fixed-point balls for the real numbers

   Main results:
     inb_add, inb_mul, inb_neg, inb_of_Q : soundness of the operations
*)
From Stdlib Require Import Qround Qabs Qminmax ZArith QArith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean powers normedspace.

(** * Rounding *)
Definition shr (w x : Z) := Z.shiftr x w.
Definition shr_up (w x : Z) := (- Z.shiftr (- x) w)%Z.

Section Rounding.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Let P := Z.to_pos (Z.shiftl 1 w).

Lemma P_spec : Zpos P = Z.shiftl 1 w /\ (0 < Z.shiftl 1 w)%Z.
Proof.
  rewrite Z.shiftl_1_l. assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
  unfold P. rewrite Z.shiftl_1_l. split; [apply Z2Pos.id|]; auto.
Qed.

Lemma shr_spec x : (Z.shiftl 1 w * shr w x <= x < Z.shiftl 1 w * shr w x + Z.shiftl 1 w)%Z.
Proof.
  destruct P_spec as [_ H]. unfold shr. rewrite Z.shiftr_div_pow2, <- Z.shiftl_1_l by auto.
  set (p := Z.shiftl 1 w) in *. set (q := (x / p)%Z).
  pose proof (Z.mod_pos_bound x _ H). pose proof (Z.div_mod x p ltac:(lia)). fold q in H1. lia.
Qed.

Lemma shr_up_spec x : (x <= Z.shiftl 1 w * shr_up w x)%Z.
Proof. unfold shr_up. pose proof (shr_spec (- x)). unfold shr in H. lia. Qed.

(* QArith_base.Qle: archimedean.v redefines <= *)
Lemma mul_round ma mb ea eb : (0 <= ea)%Z -> (0 <= eb)%Z ->
  QArith_base.Qle (Qabs ((ma # P) * (mb # P) - (shr w (ma * mb) # P)) +
   (Qabs (ma # P) * (eb # P) + Qabs (mb # P) * (ea # P) + (ea # P) * (eb # P)))
   ((shr_up w (Z.abs ma * eb + Z.abs mb * ea + ea * eb) + 1) # P).
Proof.
  intros Ha Hb. destruct P_spec as [Hp Hp0].
  pose proof (shr_spec (ma * mb)) as [S1 S2].
  pose proof (shr_up_spec (Z.abs ma * eb + Z.abs mb * ea + ea * eb)) as U.
  set (s := shr w (ma * mb)) in *. set (u := shr_up w _) in *. set (p := Z.shiftl 1 w) in *.
  unfold QArith_base.Qle, QArith_base.Qplus, QArith_base.Qmult, Qminus, Qopp, Qabs. simpl. rewrite !Pos2Z.inj_mul, Hp.
  rewrite Z.abs_eq by nia. assert (0 <= Z.abs ma)%Z by lia. assert (0 <= Z.abs mb)%Z by lia. nia.
Qed.

Lemma of_Q_round q : QArith_base.Qle (Qabs (q - (Qfloor (q * inject_Z (Z.shiftl 1 w)) # P))) (1 # P).
Proof.
  destruct P_spec as [Hp Hp0]. destruct q as [a b].
  pose proof (Qfloor_le ((a # b) * inject_Z (Z.shiftl 1 w))) as F1.
  pose proof (Qlt_floor ((a # b) * inject_Z (Z.shiftl 1 w))) as F2.
  set (f := Qfloor _) in *. set (p := Z.shiftl 1 w) in *.
  unfold QArith_base.Qle, Qlt, QArith_base.Qmult, QArith_base.Qplus, Qminus, Qopp, Qabs, inject_Z in *. simpl in *.
  rewrite Hp. rewrite Z.abs_eq; nia.
Qed.
End Rounding.

Section Near.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := A)).

Definition near (x : A) (c r : Q) := abs (x - inject_Q c) <= inject_Q r.

Lemma abs_inject_Q q : abs (inject_Q q) == inject_Q (Qabs q).
Proof.
  destruct (Qlt_le_dec q 0) as [N|N].
  - rewrite abs_neg, Qabs_neg, Qneg; [reflexivity|apply Qlt_le_weak; auto|].
    rewrite <- Q0. apply Qle. apply Qlt_le_weak; auto.
  - rewrite abs_pos, Qabs_pos; [reflexivity|auto|]. rewrite <- Q0. apply Qle; auto.
Qed.

Lemma inject_Q_minus a b : inject_Q (a - b) == inject_Q a - inject_Q b.
Proof. unfold Qminus. rewrite Qplus, Qneg. reflexivity. Qed.

Lemma near_weaken x c r c' r' : near x c r -> QArith_base.Qle (Qabs (c - c') + r) r' -> near x c' r'.
Proof.
  unfold near. intros N L.
  setoid_replace (x - inject_Q c') with ((x - inject_Q c) + (inject_Q c - inject_Q c')) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)).
  rewrite <- inject_Q_minus, abs_inject_Q.
  apply (le_trans _ (inject_Q (Qabs (c - c') + r))); [|apply Qle; auto].
  rewrite Qplus, (addC (inject_Q (Qabs _))). apply le_plus_compat. auto.
Qed.

Lemma near_inject_Q q c r : QArith_base.Qle (Qabs (q - c)) r -> near (inject_Q q) c r.
Proof. intros L. unfold near. rewrite <- inject_Q_minus, abs_inject_Q. apply Qle; auto. Qed.

Lemma near_add x y c1 c2 r1 r2 : near x c1 r1 -> near y c2 r2 -> near (x + y) (c1 + c2) (r1 + r2).
Proof.
  unfold near. intros N1 N2. rewrite !Qplus.
  setoid_replace (x + y - (inject_Q c1 + inject_Q c2)) with ((x - inject_Q c1) + (y - inject_Q c2)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le; auto.
Qed.

Lemma near_opp x c r : near x c r -> near (- x) (- c) r.
Proof.
  unfold near. rewrite Qneg. setoid_replace (- x - - inject_Q c) with (- (x - inject_Q c)) by ring.
  rewrite abs_opp. auto.
Qed.

Lemma near_mul x y c1 c2 r1 r2 : near x c1 r1 -> near y c2 r2 ->
  near (x * y) (c1 * c2) (Qabs c1 * r2 + Qabs c2 * r1 + r1 * r2).
Proof.
  unfold near. intros N1 N2. rewrite !Qplus, !Qmult, <- !abs_inject_Q.
  setoid_replace (x * y - inject_Q c1 * inject_Q c2) with
    (inject_Q c1 * (y - inject_Q c2) + inject_Q c2 * (x - inject_Q c1) + (x - inject_Q c1) * (y - inject_Q c2)) by ring.
  assert (P1 : 0 <= abs (x - inject_Q c1)) by apply abs_nonneg.
  assert (P2 : 0 <= abs (y - inject_Q c2)) by apply abs_nonneg.
  apply (le_trans _ _ _ (abs_triangle _ _)). apply le_le_plus_le.
  - apply (le_trans _ _ _ (abs_triangle _ _)). rewrite !abs_mult.
    apply le_le_plus_le; apply mul_le_compat_pos; auto; apply abs_nonneg.
  - rewrite abs_mult. apply mul_le_le_compat_pos; auto.
Qed.

Lemma near_abs x c r : near x c r -> abs x <= inject_Q (Qabs c + r).
Proof.
  unfold near. intros N. setoid_replace x with (inject_Q c + (x - inject_Q c)) at 1 by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite Qplus, abs_inject_Q. apply le_le_plus_le; auto. apply le_refl.
Qed.
End Near.

(** * Real balls *)
(* the ball with center m 2^-w and radius e 2^-w *)
Record ball := B { m : Z; e : Z }.

#[global] Instance ball_setoid : Setoid ball.
Proof. exists (@eq ball). split; auto. intros a b c -> ->; auto. Defined.

Section Containment.
Context `{R : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Variable w : Z.
Local Abbreviation P := (Z.to_pos (Z.shiftl 1%Z w)).

Definition inb (x : CRcarrier R) (b : ball) := (0 <= e b)%Z /\ abs (x - inject_Q (m b # P)) <= inject_Q (e b # P).
Definition upb (x : CRcarrier R) (b : ball) := x <= inject_Q ((m b + e b) # P).
End Containment.

(* q in units of 2^-w, rounded up *)
Definition ulps (w : Z) (q : Q) : Z := Qceiling (q * inject_Z (Z.shiftl 1 w)).

(** * Balls over a normed algebra *)

Class BallOps (Bt : Type) := {
  bt_setoid : Setoid Bt;
  bt_zero : Z -> Bt;
  bt_one : Z -> Bt;
  bt_add : Z -> Bt -> Bt -> Bt;
  bt_mul : Z -> Bt -> Bt -> Bt;
  bt_act : Z -> ball -> Bt -> Bt;
  bt_norm : Z -> Bt -> ball;
  bt_widen : Z -> Bt -> Z -> Bt;
  bt_diam : Z -> Bt -> Q;
  bt_err : Z -> nat -> Q -> nat -> Z;
  bt_err_ulps w k q n : bt_err w k q n = ulps w (qpow 2 k * (2 * qpow q n))
}.
Definition bt_rawRing {Bt} `{BallOps Bt} (w : Z) : @RawRing Bt bt_setoid :=
  {| zero := bt_zero w; one := bt_one w; add := bt_add w; mul := bt_mul w |}.
Section Sound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt}.

Class BallSound := {
  inbE : Z -> E -> Bt -> Prop;
  inbE_proper w x x' b : x == x' -> inbE w x b -> inbE w x' b;
  inbE_zero w : (0 <= w)%Z -> inbE w 0 (bt_zero w);
  inbE_one w : (0 <= w)%Z -> inbE w 1 (bt_one w);
  inbE_add w x y a b : (0 <= w)%Z -> inbE w x a -> inbE w y b -> inbE w (x + y) (bt_add w a b);
  inbE_mul w x y a b : (0 <= w)%Z -> inbE w x a -> inbE w y b -> inbE w (x * y) (bt_mul w a b);
  inbE_act w c x cb b : (0 <= w)%Z -> inb w c cb -> inbE w x b -> inbE w (c *: x)%V (bt_act w cb b);
  inbE_norm w x b : (0 <= w)%Z -> inbE w x b -> upb w `|x| (bt_norm w b);
  inbE_widen w x x' b r : (0 <= w)%Z -> inbE w x b ->
    `|x' - x| <= inject_Q (Qmake r (Z.to_pos (Z.shiftl 1 w))) -> (0 <= r)%Z -> inbE w x' (bt_widen w b r);
  inbE_diam w x y b : (0 <= w)%Z -> inbE w x b -> inbE w y b -> `|x - y| <= inject_Q (bt_diam w b)
}.
End Sound.

(** * The real numbers *)
Section Ops.
Open Scope Z_scope.
Variable w : Z.

Definition bzero := B 0 0.
Definition bone := B (Z.shiftl 1 w) 0.
Definition badd a b := B (m a + m b) (e a + e b).
Definition bmul a b :=
  B (shr w (m a * m b)) (shr_up w (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b) + 1).
Definition babs a := B (Z.abs (m a)) (e a).
End Ops.

#[global] Instance real_ball_ops : BallOps ball := {|
  bt_setoid := ball_setoid;
  bt_zero := fun _ => bzero; bt_one := bone; bt_add := fun _ => badd; bt_mul := bmul;
  bt_act := bmul; bt_norm := fun _ => babs;
  bt_widen := fun _ b r => B (m b) (e b + r);
  bt_diam := fun w b => ((2 * e b) # Z.to_pos (Z.shiftl 1 w))%Q;
  bt_err := fun w k q n => ulps w (qpow 2 k * (2 * qpow q n)); bt_err_ulps w k q n := eq_refl |}.

Section RealBalls.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RBRing: (ComRingTheory (A := R)).
#[local] Obligation Tactic := idtac.

(* a real ball is a pair (m, e) and contains the x with |x - m 2^-w| <= e 2^-w, see ball and
   inb above; the proof obligations are proved after the lemmas below *)
#[global] Program Instance real_ball_sound : BallSound (E := R) (Bt := ball) := {|
  inbE := inb |}.

Section MoreOps.
Open Scope Z_scope.
Variable w : Z.
Definition of_Q (q : Q) := B (Qfloor (q * inject_Z (Z.shiftl 1 w))) 1.
Definition bneg a := B (- m a) (e a).
Definition bmax a b := B (Z.max (m a) (m b)) (Z.max (e a) (e b)).
Definition sup a : Q := (Z.abs (m a) + e a) # Z.to_pos (Z.shiftl 1 w).

Definition ball_rawRing : @RawRing ball _ :=
  {| zero := bzero; one := bone w; add := badd; mul := bmul w |}.
Definition ball_rawRingWithOpp : @RawRingWithOpp ball _ ball_rawRing := {| opp := bneg |}.
(* inv_approx and upper are not used by the step on balls *)
Definition ball_rawFieldOps : @RawFieldOps ball _ _ ball_rawRingWithOpp :=
  {| inject_Q := of_Q; abs := babs; max := bmax; inv_approx := fun _ => bzero; upper := fun _ => 0%nat |}.
End MoreOps.

Section Lemmas.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.
Local Abbreviation P := (Z.to_pos (Z.shiftl 1%Z w)).

Lemma inb_add x y a b : inb w x a -> inb w y b -> inb w (x + y) (badd a b).
Proof.
  intros [Ea Na] [Eb Nb]. split; [simpl; lia|].
  apply (near_weaken _ _ _ _ _ (near_add _ _ _ _ _ _ Na Nb)).
  unfold QArith_base.Qle, QArith_base.Qplus, Qminus, Qopp, Qabs. simpl. nia.
Qed.

Lemma inb_neg x a : inb w x a -> inb w (- x) (bneg a).
Proof.
  intros [Ea Na]. split; auto. apply (near_weaken _ _ _ _ _ (near_opp _ _ _ Na)).
  unfold QArith_base.Qle, QArith_base.Qplus, Qminus, Qopp, Qabs. simpl. nia.
Qed.

Lemma inb_mul x y a b : inb w x a -> inb w y b -> inb w (x * y) (bmul w a b).
Proof.
  intros [Ea Na] [Eb Nb]. destruct (P_spec w w0) as [_ Hp0]. split.
  - simpl. pose proof (shr_up_spec w w0 (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)). nia.
  - apply (near_weaken _ _ _ _ _ (near_mul _ _ _ _ _ _ Na Nb)).
    apply mul_round; auto.
Qed.

Lemma inb_of_Q q : inb w (inject_Q q) (of_Q w q).
Proof. split; [simpl; lia|]. apply near_inject_Q. apply of_Q_round; auto. Qed.

Lemma inb_zero : inb w 0 bzero.
Proof.
  split; [simpl; lia|]. unfold near. rewrite <- Q0. apply near_inject_Q. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma inb_one : inb w 1 (bone w).
Proof.
  destruct (P_spec w w0) as [Hp _].  split; [simpl; lia|]. unfold near. rewrite <- Q1.
  apply near_inject_Q. assert (E : Qeq (Z.shiftl 1 w # P) 1) by (unfold Qeq; cbn [Qnum Qden]; rewrite Hp; lia).
  simpl m. simpl e. rewrite E. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma upb_add x y a b : upb w x a -> upb w y b -> upb w (x + y) (badd a b).
Proof.
  unfold upb. intros U V. apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ U V)).
  rewrite <- Qplus. apply Qle. unfold QArith_base.Qle, QArith_base.Qplus. simpl. nia.
Qed.

Lemma upb_zero : upb w 0 bzero.
Proof. unfold upb. rewrite <- Q0. apply Qle. unfold QArith_base.Qle. simpl. lia. Qed.

Lemma upb_abs x a : inb w x a -> upb w (abs x) (babs a).
Proof.
  intros [Ea Na]. unfold upb. apply (le_trans _ _ _ (near_abs _ _ _ Na)). apply Qle.
  unfold QArith_base.Qle, QArith_base.Qplus, Qabs. simpl. nia.
Qed.

Lemma upb_max x y a b :
  upb w x a -> upb w y b -> upb w (max x y) (bmax a b).
Proof.
  unfold upb. intros U V. apply max_lub; [apply (le_trans _ _ _ U)|apply (le_trans _ _ _ V)]; apply Qle;
    unfold QArith_base.Qle; simpl; nia.
Qed.

Lemma upb_sup x a : upb w x a -> x <= inject_Q (sup w a).
Proof. unfold upb, sup. intros U. apply (le_trans _ _ _ U). apply Qle. unfold QArith_base.Qle. simpl. nia. Qed.
End Lemmas.

Lemma inb_proper w (x x' : R) b : x == x' -> inb w x b -> inb w x' b.
Proof. intros E [Eb N]. split; auto. unfold near in *. rewrite <- E. auto. Qed.

Lemma inb_close w (x x' : R) b r : inb w x b -> abs (x' - x) <= inject_Q (Qmake r (Z.to_pos (Z.shiftl 1 w))) ->
  (0 <= r)%Z -> inb w x' (B (m b) (e b + r)).
Proof.
  intros [Eb N] D Hr. split; [simpl; lia|]. unfold near in *. cbn [m e].
  setoid_replace (x' - inject_Q (Qmake (m b) (Z.to_pos (Z.shiftl 1 w))))
    with ((x' - x) + (x - inject_Q (Qmake (m b) (Z.to_pos (Z.shiftl 1 w))))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)).
  apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ D N)). rewrite <- Qplus. apply Qle.
  unfold QArith_base.Qle, QArith_base.Qplus. simpl. nia.
Qed.

Next Obligation. intros w x x' b. apply inb_proper. Qed.
Next Obligation. intros w _. apply inb_zero. Qed.
Next Obligation. intros w W. apply inb_one, W. Qed.
Next Obligation. intros w x y a b _. apply inb_add. Qed.
Next Obligation. intros w x y a b W. apply inb_mul, W. Qed.
Next Obligation. intros w c x cb b W. apply inb_mul, W. Qed.
Next Obligation. intros w x b _. apply upb_abs. Qed.
Next Obligation. intros w x x' b r _. apply inb_close. Qed.
Next Obligation.
  intros w x y b _ [_ Nx] [_ Ny]. unfold near in *. set (c := inject_Q (m b # _)) in *.
  change (abs (x - y) <= inject_Q ((2 * e b)%Z # Z.to_pos (Z.shiftl 1 w))).
  setoid_replace (x - y) with ((x - c) + (c - y)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite (abs_minus_sym c y).
  apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ Nx Ny)). rewrite <- Qplus. apply Qle. apply QArith_base.Qle_lteq. right.
  unfold Qeq, QArith_base.Qplus. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. ring.
Qed.
End RealBalls.
