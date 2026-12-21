(* How close the ball solver gets to a blow-up time.  For each bound wmax on the
   precision, a run toward a time beyond the blow-up with at most 100000 steps stops when
   the next step would need more precision than wmax.  Each line prints the number of
   steps, the time reached times 10^9 (rounded down), and the final precision.  Every
   time reached is a lower bound for the blow-up time (trajectory_correct).

   y' = 1 + y^2, y(0) = 0:         solution tan t, blow-up at pi/2 = 1.5707963...
   y' = t^2 + y^2, y(0) = 0:       blow-up at 2.0031473...  (the square root of twice the
                                   first zero of the Bessel function J_{-1/4}) *)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp ball breal qr ballsolver ballreal.
Import ListNotations.
Open Scope poly_scope.

Definition tan_ivp : APIVP (C := Qr) := {| ivp_rhs := t(QrConst 1%Q + vx * vx); ivp_y0 := t(0%Q) |}.
Definition blow_ivp : APIVP (C := Qr) := {| ivp_rhs := t(QrConst 1%Q; vx * vx + vy * vy); ivp_y0 := t(0%Q; 0%Q) |}.

Time Definition tan_F := Eval vm_compute in Fis (prepare tan_ivp 20).
Definition tan_data := checked_data tan_F tan_ivp 20.
Time Definition blow_F := Eval vm_compute in Fis (prepare blow_ivp 20).
Definition blow_data := checked_data blow_F blow_ivp 20.
Close Scope poly_scope.
Open Scope Q_scope.

(* steps, time reached (times 10^9) and precision of a run *)
Definition reached (r : Z * list Z) :=
  let '(w, ss) := r in (length ss, (Qnum (time ss) * 1000000000 / Zpos (Qden (time ss)))%Z, w).
Definition tan_reached wmax := reached (choose_steps tan_data (15708 # 10000) 100000 wmax).
Definition blow_reached wmax := reached (choose_steps blow_data (20032 # 10000) 100000 wmax).

Time Eval vm_compute in tan_reached 28.
Time Eval vm_compute in tan_reached 36.
Time Eval vm_compute in tan_reached 44.

Time Eval vm_compute in blow_reached 28.
Time Eval vm_compute in blow_reached 36.
Time Eval vm_compute in blow_reached 44.
