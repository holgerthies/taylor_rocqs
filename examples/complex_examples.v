(*
   Runs of the solver for complex problems
*)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp complex ball ballreals ballsolver complexball coefficients complex_solver.
Import ListNotations.
Open Scope poly_scope.

Definition gi : PolyExpr GQ := PConst (mkGQ 0 1).

(* y' = i y, y(0) = 1: y(t) = cos t + i sin t *)
Definition rot_ivp : APIVP (C := GQ) := {| ivp_rhs := t(gi * vx); ivp_y0 := t(mkGQ 1 0) |}.
Definition rot_data := prepare (E := @cx BRealConstructive) rot_ivp.

(* y' = y^2, y(0) = i: y(t) = -(t - i)/(t^2 + 1), so y(1) = -1/2 + i/2 *)
Definition sq_ivp : APIVP (C := GQ) := {| ivp_rhs := t(vx * vx); ivp_y0 := t(mkGQ 0 1) |}.
Definition sq_data := prepare (E := @cx BRealConstructive) sq_ivp.

(* y1' = i y2, y2' = i y1, y(0) = (1, 0): y1 = cos t, y2 = i sin t *)
Definition hyp_ivp : APIVP (C := GQ) := {| ivp_rhs := t(gi * vy; gi * vx); ivp_y0 := t(mkGQ 1 0; mkGQ 0 0) |}.
Definition hyp_data := prepare (E := @cx BRealConstructive) hyp_ivp.

Open Scope Q_scope.
(* time, precision and, for each component, the real and imaginary parts of the center and
   the radius of the final ball *)
Definition cx_at {d} {ivp : APIVP (C := GQ) (d := S d)} (D : ivp_data (E := @cx BRealConstructive) ivp) T Nmax k wmax :=
  let '(w, l) := solve (Bt := cball) D T Nmax k wmax in
  let P := Z.to_pos (Z.shiftl 1 w) in
  (time (map fst l), w, map (fun b => (Qred (cr b # P), Qred (ci b # P), ce b # P)) (proj1_sig (last_ball (ball_y0 D w) l))).

Time Eval native_compute in cx_at rot_data 1 20 1000 40.
Time Eval native_compute in cx_at rot_data 4 20 1000 60.
Time Eval native_compute in cx_at sq_data 1 20 1000 40.
Time Eval native_compute in cx_at sq_data 1 20 1000 60.
Time Eval native_compute in cx_at hyp_data 1 20 1000 40.
