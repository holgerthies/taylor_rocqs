(*
   Balls over other types of integers and rational numbers

   A type that represents the balls of another one, with operations that give the same
   results, has all properties of these balls.  This is used for the real and complex balls
   over the integers of an Arithmetic (arithmetic.v).

   Definitions:
     BallImpl Bt B == the type B represents the balls Bt: repr b is the ball for which b
         stands, abst is its inverse, and the operations agree with those of Bt
     impl_ops == the operations of B
     iball, icball == real and complex balls over an Arithmetic; they are the balls of the
         solver if there is an instance of Arithmetic

   Main results:
     impl_sound, impl_approx, impl_coeffs, impl_parts : B encloses the exact values
     impl_rounding, impl_approx_rounded, impl_coeff_norm : its rounding errors are bounded
*)
From Stdlib Require Import ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean powers normedspace complex polyivp coefficients.
Require Export arithmetic.
Require Import ball rounding ballreals complexball ballsolver stepbounds error real_solver complex_solver streaming output.

Class BallImpl (Bt B : Type) `{BO : BallOps Bt} := {
  repr : B -> Bt;
  abst : Bt -> B;
  impl_add : Z -> B -> B -> B;
  impl_mul : Z -> B -> B -> B;
  impl_act : Z -> ball -> B -> B;
  repr_abst b : repr (abst b) = b;
  repr_add w a b : repr (impl_add w a b) = bt_add w (repr a) (repr b);
  repr_mul w a b : repr (impl_mul w a b) = bt_mul w (repr a) (repr b);
  repr_act w c b : repr (impl_act w c b) = bt_act w c (repr b)
}.

Section Impl.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context (Bt : Type) {B : Type} `{BO : BallOps Bt} `{BI : !BallImpl Bt B} `{AR : Arithmetic}.

Definition impl_setoid : Setoid B.
Proof. exists (@eq B). split; auto. intros a b c -> ->; auto. Defined.

Definition impl_ops : BallOps B := {|
  bt_setoid := impl_setoid;
  bt_zero w := abst (bt_zero w); bt_one w := abst (bt_one w);
  bt_add := impl_add; bt_mul := impl_mul; bt_act := impl_act;
  bt_norm w b := bt_norm w (repr b); bt_widen w b r := abst (bt_widen w (repr b) r);
  bt_diam w b := bt_diam w (repr b); bt_err := rat_err; bt_err_ulps := rat_err_spec |}.
#[local] Existing Instance impl_ops | 0.

Context `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.

Definition impl_sound : BallSound (CR := CR) (E := E) (Bt := B).
Proof.
  refine {| inbE w x b := inbE w x (repr b) |}; intros w; cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen bt_diam impl_ops];
    intros; rewrite ?repr_abst, ?repr_add, ?repr_mul, ?repr_act;
    eauto using inbE_proper, inbE_zero, inbE_one, inbE_add, inbE_mul, inbE_act, inbE_norm, inbE_widen, inbE_diam.
Defined.
#[local] Existing Instance impl_sound | 0.

Section Rounding.
Context `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)}.

Lemma rounded_repr K w (b : B) c d : rounded (CR := CR) (E := E) (Bt := Bt) K w (repr b) c d -> rounded (CR := CR) (E := E) (Bt := B) K w b c d.
Proof. intros X. exact X. Qed.

Definition impl_rounding : BoundedRounding (CR := CR) (E := E) (Bt := B).
Proof.
  refine {| bt_loss := bt_loss (CR := CR) (E := E) (Bt := Bt) |}; intros w; intros; try apply rounded_repr;
    cbn [bt_zero bt_one bt_add bt_mul bt_act bt_norm bt_widen impl_ops]; rewrite ?repr_abst, ?repr_add, ?repr_mul, ?repr_act.
  - apply zero_rounded; assumption.
  - apply one_rounded; assumption.
  - apply add_rounded; assumption.
  - apply mul_rounded; assumption.
  - apply act_rounded; assumption.
  - apply norm_rounded; assumption.
  - apply widen_rounded; assumption.
Defined.
End Rounding.

Section Values.
Context `{BA : !BallApprox E Bt}.
Definition impl_bt_of : BallApprox E B := fun w x => abst (bt_of w x).
#[local] Existing Instance impl_bt_of | 0.

Lemma impl_approx `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} : ApproxSound (CR := CR) (E := E) (Bt := B).
Proof. intros w w0 x. cbn. unfold bt_of, impl_bt_of. rewrite repr_abst. apply bt_of_inb, w0. Qed.

Lemma impl_approx_rounded `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{!ApproxRounded (CR := CR) (E := E) (Bt := Bt)} :
  ApproxRounded (CR := CR) (E := E) (Bt := B) (BB := impl_rounding).
Proof. intros w x q w0 Hq. cbn. unfold bt_of, impl_bt_of. rewrite repr_abst. apply approx_diam; assumption. Qed.
End Values.

Section Coeffs.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}.
Definition impl_c_ball : CoeffBall C B := fun w c n => abst (c_ball w c n).
#[local] Existing Instance impl_c_ball | 0.

Lemma impl_coeffs `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)} : CoeffsSound (CR := CR) (E := E) (Bt := B) (C := C).
Proof.
  constructor; try apply CS. intros w w0 c n. cbn [inbE impl_sound]. unfold c_ball, impl_c_ball. rewrite repr_abst. apply c_ball_inb, w0.
Qed.

Lemma impl_coeff_norm `{BB : !BoundedRounding (CR := CR) (E := E) (Bt := Bt)} `{CN : !CoeffNorm C}
  `{NS : !CoeffNormSound (CR := CR) (E := E) (Bt := Bt) (C := C)} : CoeffNormSound (CR := CR) (E := E) (Bt := B) (C := C) (BB := impl_rounding).
Proof.
  constructor; try apply NS. intros w w0 c n.
  exact (eq_ind_r (fun b : Bt => rounded (CR := CR) (E := E) (Bt := Bt) (bt_loss (CR := CR) (E := E) (Bt := Bt)) w b (c_norm c * (1 # n)) 0)
    (c_ball_rounded w w0 c n) (repr_abst (c_ball w c n))).
Qed.
End Coeffs.

Definition impl_ball_parts `{BP : !BallParts Bt} : BallParts B := {| parts := parts; ball_parts b := ball_parts (repr b) |}.
Definition impl_parts `{BP : !BallParts Bt} `{PS : !PartsSound E Bt} : PartsSound E B (BP := impl_ball_parts).
Proof. exists (real_parts (E := E) (Bt := Bt)). intros w x b Hb. exact (real_parts_in w x (repr b) Hb). Defined.
End Impl.

(** * Real and complex balls *)
Section Balls.
Context `{AR : Arithmetic}.

Record iball := IB { im : integer; ie : integer }.
Record icball := ICB { icr : integer; ici : integer; ice : integer }.

(* the shifts of ball.v, with the precision w as an integer *)
Definition int_shr (w x : integer) := int_shiftr x w.
Definition int_shr_up (w x : integer) := int_opp (int_shiftr (int_opp x) w).

Definition ib_mul (w : Z) a b := let w := int_of_Z w in
  IB (int_shr w (int_mul (im a) (im b)))
     (int_add (int_shr_up w (int_add (int_add (int_mul (int_abs (im a)) (ie b)) (int_mul (int_abs (im b)) (ie a))) (int_mul (ie a) (ie b)))) (int_of_Z 1)).

Definition icn a := int_add (int_abs (icr a)) (int_abs (ici a)).
Definition icb_mul (w : Z) a b := let w := int_of_Z w in
  ICB (int_shr w (int_sub (int_mul (icr a) (icr b)) (int_mul (ici a) (ici b))))
      (int_shr w (int_add (int_mul (icr a) (ici b)) (int_mul (ici a) (icr b))))
      (int_add (int_shr_up w (int_add (int_add (int_mul (icn a) (ice b)) (int_mul (icn b) (ice a))) (int_mul (ice a) (ice b)))) (int_of_Z 2)).

Definition ib_abst (b : ball) := IB (int_of_Z (m b)) (int_of_Z (e b)).
Definition icb_abst (b : cball) := ICB (int_of_Z (cr b)) (int_of_Z (ci b)) (int_of_Z (ce b)).

#[local] Ltac ints := intros; cbv zeta; cbn; cbv [int_shr int_shr_up icn]; cbn;
  repeat first [rewrite Z_of_int_of_Z|rewrite int_add_spec|rewrite int_sub_spec|rewrite int_mul_spec|rewrite int_opp_spec|rewrite int_abs_spec|rewrite int_shiftr_spec];
  try reflexivity.

#[global] Instance real_impl : BallImpl ball iball.
Proof.
  unshelve refine {| repr b := B (Z_of_int (im b)) (Z_of_int (ie b)); abst := ib_abst;
    impl_add w a b := IB (int_add (im a) (im b)) (int_add (ie a) (ie b)); impl_mul := ib_mul;
    impl_act w c b := ib_mul w (ib_abst c) b |}; ints. destruct b; reflexivity.
Defined.

#[global] Instance complex_impl : BallImpl cball icball.
Proof.
  unshelve refine {| repr b := CB (Z_of_int (icr b)) (Z_of_int (ici b)) (Z_of_int (ice b)); abst := icb_abst;
    impl_add w a b := ICB (int_add (icr a) (icr b)) (int_add (ici a) (ici b)) (int_add (ice a) (ice b)); impl_mul := icb_mul;
    impl_act w c b := icb_mul w (icb_abst (cb_real c)) b |}; ints. destruct b; reflexivity.
Defined.
(* these balls are used if there is an instance of Arithmetic *)
#[global] Instance iball_type : BallType Qr iball | 0 := {}.
#[global] Instance iball_ops : BallOps iball | 0 := impl_ops ball.
#[global] Instance iball_coeff : CoeffBall Qr iball | 0 := impl_c_ball ball.
#[global] Instance iball_approx : BallApprox BR iball | 0 := impl_bt_of ball.
#[global] Instance iball_parts : BallParts iball | 0 := impl_ball_parts ball.
#[global] Instance iball_sound `{CR : ConstructiveReals} : BallSound (CR := CR) (E := (CRcarrier CR)) (Bt := iball) | 0 := impl_sound ball.
#[global] Instance iball_rounding `{CR : ConstructiveReals} : BoundedRounding (CR := CR) (E := (CRcarrier CR)) (Bt := iball) | 0 := impl_rounding ball.
#[global] Instance iball_coeffs_sound `{CR : ConstructiveReals} : CoeffsSound (CR := CR) (E := (CRcarrier CR)) (Bt := iball) (C := Qr) | 0 := impl_coeffs ball.
#[global] Instance iball_coeff_norm `{CR : ConstructiveReals} : CoeffNormSound (CR := CR) (E := (CRcarrier CR)) (Bt := iball) (C := Qr) | 0 := impl_coeff_norm ball.
#[global] Instance iball_parts_sound `{CR : ConstructiveReals} : PartsSound (CR := CR) (CRcarrier CR) iball | 0 := impl_parts ball.
#[global] Instance iball_approx_sound : ApproxSound (CR := BRealConstructive) (E := BR) (Bt := iball) | 0 := impl_approx ball.
#[global] Instance iball_approx_rounded : ApproxRounded (CR := BRealConstructive) (E := BR) (Bt := iball) | 0 := impl_approx_rounded ball.
#[global] Instance iball_to_ball : ToBall iball | 0 := repr (Bt := ball).
#[global] Instance iball_to_ball_sound : ToBallSound iball | 0.
Proof. intros w x b X. exact X. Qed.

#[global] Instance icball_type : BallType GQ icball | 0 := {}.
#[global] Instance icball_ops : BallOps icball | 0 := impl_ops cball.
#[global] Instance icball_coeff : CoeffBall GQ icball | 0 := impl_c_ball cball.
#[global] Instance icball_approx : BallApprox (@cx BRealConstructive) icball | 0 := impl_bt_of cball.
#[global] Instance icball_parts : BallParts icball | 0 := impl_ball_parts cball.
#[global] Instance icball_sound `{CR : ConstructiveReals} : BallSound (CR := CR) (E := (@cx CR)) (Bt := icball) | 0 := impl_sound cball.
#[global] Instance icball_rounding `{CR : ConstructiveReals} : BoundedRounding (CR := CR) (E := (@cx CR)) (Bt := icball) | 0 := impl_rounding cball.
#[global] Instance icball_coeffs_sound `{CR : ConstructiveReals} : CoeffsSound (CR := CR) (E := (@cx CR)) (Bt := icball) (C := GQ) | 0 := impl_coeffs cball.
#[global] Instance icball_coeff_norm `{CR : ConstructiveReals} : CoeffNormSound (CR := CR) (E := (@cx CR)) (Bt := icball) (C := GQ) | 0 := impl_coeff_norm cball.
#[global] Instance icball_parts_sound `{CR : ConstructiveReals} : PartsSound (CR := CR) (@cx CR) icball | 0 := impl_parts cball.
#[global] Instance icball_approx_sound : ApproxSound (CR := BRealConstructive) (E := (@cx BRealConstructive)) (Bt := icball) | 0 := impl_approx cball.
#[global] Instance icball_approx_rounded : ApproxRounded (CR := BRealConstructive) (E := (@cx BRealConstructive)) (Bt := icball) | 0 := impl_approx_rounded cball.
End Balls.
