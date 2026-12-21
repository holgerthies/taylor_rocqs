From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp ball breal brealcr ballsolver complex complexball complexreach.
Import ListNotations.
Open Scope poly_scope.

(* y' = i y, y(0) = 1: y(t) = cos t + i sin t *)
Definition gi : PolyExpr GQ := PConst (mkGQ 0 1).
Definition rot_ivp : APIVP (C := GQ) := {| ivp_rhs := t(gi * vx); ivp_y0 := t(mkGQ 1 0) |}.
Definition rot_data := prepare (E := @cx BRealConstructive) rot_ivp 20.

Open Scope Q_scope.
(* time, precision and, for each component, the real and imaginary parts of the center and
   the radius of the final ball *)
Definition cx_at {d} {ivp : APIVP (C := GQ) (d := S d)} {Nmax} (D : ivp_data (E := @cx BRealConstructive) ivp Nmax) T k wmax :=
  let '(w, ss) := choose_steps (Bt := cball) D T k wmax in
  let P := Z.to_pos (Z.shiftl 1 w) in
  (time ss, w, option_map (fun y => map (fun b => (Qred (cr b # P), Qred (ci b # P), ce b # P)) (proj1_sig y))
     (grun D w (guard wmax) (order Nmax w) ss (ball_y0 D w))).

Time Eval vm_compute in cx_at rot_data 1 1000 40.
