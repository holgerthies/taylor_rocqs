(* Drawing solutions computed by the ball solver (balls/ballsolver.v).

     plot (solution D T k wmax)               draws the solution in a window
     plot (solution D T k wmax) to "name"     writes the picture to name.png

     plot_fast (solution D T k wmax)
     plot_fast (solution D T k wmax) to "name"  do the same with extracted OCaml code

   are tactics, which leave the goal unchanged.  D is the data of the IVP, as for
   solve: the solution is computed until time T with at most k steps and precision
   at most wmax.  Real and complex balls are supported; another ball type needs an
   instance of BallParts. *)
From Stdlib Require Import ZArith QArith List.
Require Import algebra tuple polynomial polyivp ball algebraball ballstep ballsolver ballreal ballrun.
Require Import complex complexball complexreach.
Import ListNotations.
(* the integers of the extracted code are those of zarith *)
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.

Section Points.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt}
  `{BO : BallOps Bt} `{BP : BallParts Bt}.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

(* the points of a run l from the ball y at time t, with their times *)
Fixpoint run_points (t : Q) (y : Bt^(S d)) (l : list (Z * Bt^(S d))) : list (Q * Bt^(S d)) :=
  (t, y) :: match l with [] => [] | (s, y') :: l' =>
    run_points (Qred (t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))) y' l' end.

(* The points for plot.py.  First row: the precision w and the number of real parts of a
   component.  Then for each point the numerator and the denominator of the time, and for
   each real part of each component the midpoint, the radius and the midpoint of the
   derivative, in units 2^-w *)
Definition plot_data (T : Q) (k : nat) (wmax : Z) : list (list Z) :=
  let '(w, l) := solve (Bt := Bt) D T k wmax in
  [w; Z.of_nat parts] ::
  map (fun '(t, y) => Qnum t :: Zpos (Qden t) ::
         flat_map (fun '((c, r), (v, _)) => [c; r; v])
           (combine (flat_map ball_parts (proj1_sig y)) (flat_map ball_parts (slope w (ball_rhs w d ivp.(ivp_rhs)) y))))
    (run_points 0 (ball_y0 D w) l).
End Points.

Declare ML Module "taylor_plot.plugin".

(* the ball type is found from the type of the coefficients *)
Class PlotBall (C Bt : Type) := {}.
#[global] Instance plot_real : PlotBall qr.Qr ball := {}.
#[global] Instance plot_complex : PlotBall GQ cball := {}.

Definition solution {C Bt E : Type} `{PB : PlotBall C Bt} `{RawRingWithOpp (A := C)} `{CB : !CoeffBall C Bt}
  `{BA : !BallApprox E Bt} `{BO : !BallOps Bt} `{BP : !BallParts Bt} {d} {ivp : APIVP (C := C) (d := S d)} {Nmax}
  (D : ivp_data (E := E) ivp Nmax) (T : Q) (k : nat) (wmax : Z) : list (list Z) := plot_data (Bt := Bt) D T k wmax.
