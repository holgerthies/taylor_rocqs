(*
   Runs of the solver for real problems
*)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp ball ballreals ballsolver real_solver coefficients.
Import ListNotations.
Open Scope poly_scope.

(* y' = y, y(0) = 1: y(t) = e^t *)
Definition exp_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vx); ivp_y0 := t(1%Q) |}.
Definition exp_data := prepare (E := BR) exp_ivp.

(* y' = 1 + y^2, y(0) = 0: y(t) = tan t *)
Definition ric_ivp : APIVP (C := Qr) := {| ivp_rhs := t(1%Q + vx * vx); ivp_y0 := t(0%Q) |}.
Definition ric_data := prepare (E := BR) ric_ivp.

(* x' = y, y' = -x, (x, y)(0) = (0, 1): x = sin t, y = cos t *)
Definition osc_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vy; - vx); ivp_y0 := t(0%Q; 1%Q) |}.
Definition osc_data := prepare (E := BR) osc_ivp.

(* van der Pol: x' = y, y' = 1/2 (1 - x^2) y - x *)
Definition vdp_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; (1#2)%Q * (1%Q - vx * vx) * vy - vx); ivp_y0 := t(0%Q; (1#10)%Q) |}.
Definition vdp_data := prepare (E := BR) vdp_ivp.

(* Lorenz: x' = 10 (y - x), y' = x (28 - z) - y, z' = x y - 8/3 z *)
Definition lorenz_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (28%Q - vz) - vy; vx * vy - (8#3)%Q * vz); ivp_y0 := t(1%Q; 1%Q; 1%Q) |}.
Definition lorenz_data := prepare (E := BR) lorenz_ivp.

Open Scope Q_scope.
(* time and, for each component, center and radius of ball n at time T,
   with orders at most Nmax, at most k steps and precision at most wmax *)
Definition at_T {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) T Nmax k wmax (n : N) :=
  let '(t, ys) := endpoint D T Nmax k wmax in
  (t, map (fun x => let b := bs x n in (Qred (ball_center n b), ball_radius n b)) ys).

Time Eval native_compute in at_T exp_data (35#32) 40 1000 40 20.
Time Eval native_compute in at_T ric_data (57#64) 40 1000 40 20.
Time Eval native_compute in at_T osc_data (21#8) 40 1000 40 20.
Time Eval native_compute in at_T vdp_data (5#8) 20 1000 40 20.
Time Eval native_compute in at_T lorenz_data (5#512) 20 1000 40 20.
Time Eval native_compute in at_T osc_data (5#8) 40 1000 40 50.

(* a real initial value: continue y' = y from the ball real y(1/8) = e^(1/8) of the run
   above, for another 1/8; the result encloses e^(1/4) = 1.2840... *)
Definition exp_mid : BReal := nth 0 (snd (endpoint exp_data (1#8) 40 1000 40)) czero.
Definition exp_data2 := with_start exp_data t(exp_mid).
Time Eval native_compute in at_T exp_data2 (1#8) 40 1000 40 20.
