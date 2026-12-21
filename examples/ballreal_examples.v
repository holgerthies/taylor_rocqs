From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp ball breal brealcr qr ballsolver ballreal.
Import ListNotations.
Open Scope poly_scope.

(* y' = y;  y' = 1 + y^2;  sin/cos;  van der Pol (mu = 1/2);  Lorenz *)
Definition exp_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vx); ivp_y0 := t(1%Q) |}.
Definition tan_ivp : APIVP (C := Qr) := {| ivp_rhs := t(1%Q + vx * vx); ivp_y0 := t(0%Q) |}.
Definition sc_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vy; - vx); ivp_y0 := t(0%Q; 1%Q) |}.
Definition vdp_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; (1#2)%Q * (1%Q - vx * vx) * vy - vx); ivp_y0 := t(0%Q; (1#10)%Q) |}.
Definition lorenz_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (28%Q - vz) - vy; vx * vy - (8#3)%Q * vz);
     ivp_y0 := t(1%Q; 1%Q; 1%Q) |}.

Time Definition exp_F := Eval vm_compute in Fis (prepare exp_ivp 40).
Time Definition exp_data := checked_data exp_F exp_ivp 40.
Time Definition tan_F := Eval vm_compute in Fis (prepare tan_ivp 40).
Time Definition tan_data := checked_data tan_F tan_ivp 40.
Time Definition sc_F := Eval vm_compute in Fis (prepare sc_ivp 40).
Time Definition sc_data := checked_data sc_F sc_ivp 40.
Time Definition vdp_F := Eval vm_compute in Fis (prepare vdp_ivp 20).
Time Definition vdp_data := checked_data vdp_F vdp_ivp 20.
Time Definition lorenz_F := Eval vm_compute in Fis (prepare lorenz_ivp 20).
Time Definition lorenz_data := checked_data lorenz_F lorenz_ivp 20.

Open Scope Q_scope.
(* time and, for each component, center and radius of ball n at time T,
   with at most k steps and precision at most wmax *)
Definition at_T {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax} (D : ivp_data (E := BR) ivp Nmax) T k wmax (n : nat) :=
  let '(t, ys) := endpoint D T k wmax in
  (t, map (fun x => let b := bs x n in (Qred (ball_center n b), ball_radius n b)) ys).

Time Eval vm_compute in at_T exp_data (35#32) 1000 40 20.
Time Eval vm_compute in at_T tan_data (57#64) 1000 40 20.
Time Eval vm_compute in at_T sc_data (21#8) 1000 40 20.
Time Eval vm_compute in at_T vdp_data (5#8) 1000 40 20.
Time Eval vm_compute in at_T lorenz_data (5#512) 1000 40 20.
Time Eval vm_compute in at_T sc_data (5#8) 1000 40 50.

(* a real initial value: continue y' = y from the ball real y(1/8) = e^(1/8) of the run
   above, for another 1/8; the result encloses e^(1/4) = 1.2840... *)
Definition exp_mid : BReal := nth 0 (snd (endpoint exp_data (1#8) 1000 40)) czero.
Definition exp_data2 := with_start exp_data t(exp_mid).
Time Eval vm_compute in at_T exp_data2 (1#8) 1000 40 20.
