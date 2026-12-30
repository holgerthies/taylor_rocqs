(* Drawing solutions computed by the ball solver (solver/ballsolver.v).

     plot (solution D T k wmax)               draws the solution in a window
     plot (solution D T k wmax) to "name"     writes the picture to name.png

     plot_fast (solution D T k wmax)
     plot_fast (solution D T k wmax) to "name"  do the same with extracted OCaml code

   are tactics, which leave the goal unchanged.

     plot (paths ivp w N s [p1; p2; ...]), also with plot_fast and with to "name"

   draws the solution of a complex problem in complex time along the paths p1, p2, ... from
   time 0.  A path is the list of its line segments (solver/complextime.v), each computed with
   2^s steps, precision w and order N.

     real_ivp p y0 Nmax, complex_ivp p y0 Nmax
                            the data D of the problem y' = p(y), y(0) = y0, with order at most Nmax

   are terms.  The points in solution are proved correct in theories/solver/output.v
   (solution_correct).  To print solutions, see table and digits there.

     digits_fast n x        prints digits n x, computed with extracted OCaml code

     plot_fast (phase (solution D T k wmax))            only the phase space, colored by time
     plot_fast (step_sizes (solution D T k wmax))       the solution, the radii of the balls and the step sizes
     plot_fast (bodies (solution D T k wmax))           the orbits of the three bodies for the problem FIGURE8
                                                        (theories/examples/testsystems.v)

   draw other pictures of a solution.

   D is the data of the IVP, as for solve: the solution is computed until time T with at
   most k steps and precision at most wmax.  Real and complex balls are supported; another
   ball type needs an instance of BallParts. *)
From Stdlib Require Import ZArith QArith Qround List.
Require Export output.
Require Import tuple algebra polyivp ball ballstep ballsolver real_solver streaming coefficients complex_solver.
Require Import complex ballreals complexball complextime.
Import ListNotations.
(* the integers of the extracted code are those of zarith *)
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.

Section Paths.
Context {d : nat} (ivp : APIVP (C := GQ) (d := S d)) (w : Z) (N : nat) (s : Z).
Let F := ball_rhs w d ivp.(ivp_rhs).

(* the points after each of n steps in the direction o, each with its time *)
Fixpoint segment_points Fo Do o (n : nat) (p : GQ * cball^(S d)) : list (GQ * cball^(S d)) :=
  match n with O => [] | S n' =>
    match run w Fo Do (const_order N [s]) (snd p) with None => [] | Some y =>
      let h := Qmake 1 (Z.to_pos (Z.shiftl 1 s)) in
      let p' := (mkGQ (Qred (gre (fst p) + gre o * h)) (Qred (gim (fst p) + gim o * h)), y) in
      p' :: segment_points Fo Do o n' p' end end.

Fixpoint path_points (os : list GQ) (p : GQ * cball^(S d)) : list (GQ * cball^(S d)) :=
  match os with [] => [] | o :: os' =>
    let rhs := scale_rhs o ivp.(ivp_rhs) in
    let l := segment_points (ball_rhs w d rhs) (ball_coeffs w d rhs)
      o (2 ^ Z.to_nat s)%nat p in
    l ++ path_points os' (last l p) end.

(* The points for plot.py.  First row: w and 0.  Then for each point the number of the path,
   the numerator and the denominator of the real and of the imaginary part of the time, and
   the midpoints and radii as in solution *)
Definition paths (ps : list (list GQ)) : list (list Z) :=
  let p0 := (mkGQ 0 0, tuple_map (fun c => c_ball w c 1) ivp.(ivp_y0)) in
  [w; 0%Z] :: flat_map (fun '(i, os) =>
    map (fun '(t, y) => Z.of_nat i :: Qnum (gre t) :: Zpos (Qden (gre t)) :: Qnum (gim t) :: Zpos (Qden (gim t)) ::
        flat_map (fun '(c, r) => [c; r]) (flat_map ball_parts (proj1_sig y)))
      (p0 :: path_points os p0)) (combine (seq 0 (length ps)) ps).
End Paths.

Declare ML Module "taylor_plot.plugin".

(* the row that digits_fast n x prints *)
Definition digits_row (n : nat) (x : BReal) : list (list Z) :=
  let '(a, b) := digits n x in [[Z.of_nat n; Qnum a; Qnum b]].

(** * Other pictures *)

(* the first row of the points also chooses the picture *)
Definition phase (points : list (list Z)) : list (list Z) :=
  match points with (w :: p :: _) :: rows => [w; p; 1; 2]%Z :: rows | _ => points end.
Definition step_sizes (points : list (list Z)) : list (list Z) :=
  match points with (w :: p :: _) :: rows => [w; p; 1; 3]%Z :: rows | _ => points end.

(* FIGURE8 has the differences a = r2 - r1 and b = r3 - r1 of the positions as variables.  This gives the
   positions r1 = - (a + b) / 3, r2 = (2 a - b) / 3 and r3 = (2 b - a) / 3, to be drawn in the plane. *)
Definition bodies (points : list (list Z)) : list (list Z) :=
  match points with [] => [] | head :: rows => [hd 0%Z head; 2%Z; 1%Z; 1%Z] ::
    map (fun row => firstn 2 row ++ flat_map (fun '(p, q) => flat_map (fun i =>
      let c := (p * nth (2 + 2 * i) row 0 + q * nth (6 + 2 * i) row 0)%Z in
      let r := (nth (3 + 2 * i) row 0 + nth (7 + 2 * i) row 0)%Z in
      [(c / 3)%Z; (r + 1)%Z]) [0; 1]%nat)
      [(-1, -1); (2, -1); (-1, 2)]%Z) rows end.

(** * Problems *)

(* the real problem y' = rhs(y), y(0) = y0, solved with order at most Nmax *)
Definition real_ivp {d} (rhs : (PolyExpr Qr)^(S d)) (y0 : Qr^(S d)) (Nmax : nat) := prepare (E := BR) {| ivp_rhs := rhs; ivp_y0 := y0 |} Nmax.
(* the same with complex numbers *)
Definition complex_ivp {d} (rhs : (PolyExpr GQ)^(S d)) (y0 : GQ^(S d)) (Nmax : nat) :=
  prepare (E := @cx BRealConstructive) {| ivp_rhs := rhs; ivp_y0 := y0 |} Nmax.
