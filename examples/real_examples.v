(*
   Runs of the solver for real problems
*)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp ball ballreals ballsolver real_solver testsystems coefficients.
Import ListNotations.
Open Scope poly_scope.

Definition exp_data := prepare (E := BR) exp_ivp 40.
Definition ric_data := prepare (E := BR) ric_ivp 40.
Definition osc_data := prepare (E := BR) osc_ivp 40.
Definition vdp_data := prepare (E := BR) vdp_ivp 20.
Definition lorenz_data := prepare (E := BR) lorenz_ivp 20.

Open Scope Q_scope.
(* time and, for each component, center and radius of ball n at time T,
   with at most k steps and precision at most wmax *)
Definition at_T {d} {ivp : APIVP (C := Qr) (d := S d)} {Nmax} (D : ivp_data (E := BR) ivp Nmax) T k wmax (n : N) :=
  let '(t, ys) := endpoint D T k wmax in
  (t, map (fun x => let b := bs x n in (Qred (ball_center n b), ball_radius n b)) ys).

Time Eval vm_compute in at_T exp_data (35#32) 1000 40 20.
Time Eval vm_compute in at_T ric_data (57#64) 1000 40 20.
Time Eval vm_compute in at_T osc_data (21#8) 1000 40 20.
Time Eval vm_compute in at_T vdp_data (5#8) 1000 40 20.
Time Eval vm_compute in at_T lorenz_data (5#512) 1000 40 20.
Time Eval vm_compute in at_T osc_data (5#8) 1000 40 50.

(* a real initial value: continue y' = y from the ball real y(1/8) = e^(1/8) of the run
   above, for another 1/8; the result encloses e^(1/4) = 1.2840... *)
Definition exp_mid : BReal := nth 0 (snd (endpoint exp_data (1#8) 1000 40)) czero.
Definition exp_data2 := with_start exp_data t(exp_mid).
Time Eval vm_compute in at_T exp_data2 (1#8) 1000 40 20.
