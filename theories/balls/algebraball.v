(* Balls over a normed algebra E.  A type Bt of balls comes with operations at working
   precision w (BallOps): the ring operations, the action of a real ball (ball.v), a real
   ball bounding the norm, and widening by r 2^-w.  Soundness (BallSound): a relation
   "x lies in b" between E and Bt that the operations respect.  The real balls of ball.v
   are the instance E = R (real_ball_ops, real_ball_sound). *)
From Stdlib Require Import ZArith QArith Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean normedspace normedalgebra ball.

Class BallOps (Bt : Type) := {
  bt_setoid : Setoid Bt;
  bt_zero : Z -> Bt;
  bt_one : Z -> Bt;
  bt_add : Z -> Bt -> Bt -> Bt;
  bt_mul : Z -> Bt -> Bt -> Bt;
  bt_opp : Z -> Bt -> Bt;
  (* the product with a real ball *)
  bt_act : Z -> ball -> Bt -> Bt;
  (* a real ball whose upper end bounds the norm *)
  bt_norm : Z -> Bt -> ball;
  (* the ball enlarged by r 2^-w *)
  bt_widen : Z -> Bt -> Z -> Bt
}.
Definition bt_rawRing {Bt} `{BallOps Bt} (w : Z) : @RawRing Bt bt_setoid :=
  {| zero := bt_zero w; one := bt_one w; add := bt_add w; mul := bt_mul w |}.
Definition bt_rawRingWithOpp {Bt} `{BallOps Bt} (w : Z) : @RawRingWithOpp Bt _ (bt_rawRing w) :=
  {| opp := bt_opp w |}.

Section Sound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Notation "`| x |" := (norm x) (at level 0, x at level 99).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt}.

Class BallSound := {
  inbE : Z -> E -> Bt -> Prop;
  inbE_proper w x x' b : x == x' -> inbE w x b -> inbE w x' b;
  inbE_zero w : (0 <= w)%Z -> inbE w 0 (bt_zero w);
  inbE_one w : (0 <= w)%Z -> inbE w 1 (bt_one w);
  inbE_add w x y a b : (0 <= w)%Z -> inbE w x a -> inbE w y b -> inbE w (x + y) (bt_add w a b);
  inbE_mul w x y a b : (0 <= w)%Z -> inbE w x a -> inbE w y b -> inbE w (x * y) (bt_mul w a b);
  inbE_act w c x cb b : (0 <= w)%Z -> inb w c cb -> inbE w x b -> inbE w (vscale c x) (bt_act w cb b);
  inbE_norm w x b : (0 <= w)%Z -> inbE w x b -> upb w `|x| (bt_norm w b);
  inbE_widen w x x' b r : (0 <= w)%Z -> inbE w x b ->
    `|vsub x' x| <= inject_Q (Qmake r (Z.to_pos (Z.shiftl 1 w))) -> (0 <= r)%Z -> inbE w x' (bt_widen w b r)
}.
End Sound.

(* the real balls of ball.v *)
#[global] Instance real_ball_ops : BallOps ball := {|
  bt_setoid := ball_setoid;
  bt_zero := fun _ => bzero; bt_one := bone; bt_add := fun _ => badd; bt_mul := bmul;
  bt_opp := fun _ => bneg; bt_act := bmul; bt_norm := fun _ => babs;
  bt_widen := fun _ b r => B (m b) (e b + r) |}.

Section RealBalls.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RBRing: (ComRingTheory (A := R)).

Lemma inb_proper w (x x' : R) b : x == x' -> inb w x b -> inb w x' b.
Proof. intros E [Eb N]. split; auto. unfold near in *. rewrite <- E. auto. Qed.

(* a point close to a point of b lies in b enlarged by the distance *)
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

#[global] Instance real_ball_sound : BallSound (E := R) (Bt := ball).
Proof.
  refine {| inbE := inb |}.
  - intros w x x' b. apply inb_proper.
  - intros w _. apply inb_zero.
  - intros w W. apply inb_one, W.
  - intros w x y a b _. apply inb_add.
  - intros w x y a b W. apply inb_mul, W.
  - intros w c x cb b W. apply inb_mul, W.
  - intros w x b _. apply upb_abs.
  - intros w x x' b r _. apply inb_close.
Defined.
End RealBalls.
