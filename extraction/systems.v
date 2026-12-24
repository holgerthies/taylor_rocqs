(* The extracted ball solver (balls/ballrun.v) and its example systems.  main.ml runs them. *)
From Stdlib Require Import String ZArith QArith List.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlNativeString ExtrOcamlZBigInt.
Require Import tuple polyivp complex ball breal ballsolver ballreal complexball ballrun.
Import ListNotations.
Open Scope poly_scope.
Open Scope string_scope.

Definition exp_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vx); ivp_y0 := t(1%Q) |}.
Definition tan_ivp : APIVP (C := Qr) := {| ivp_rhs := t(1%Q + vx * vx); ivp_y0 := t(0%Q) |}.
Definition sc_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vy; - vx); ivp_y0 := t(0%Q; 1%Q) |}.
(* y' = t^2 + y^2 *)
Definition riccati_ivp : APIVP (C := Qr) := {| ivp_rhs := t(1%Q; vx * vx + vy * vy); ivp_y0 := t(0%Q; 0%Q) |}.
(* van der Pol, mu = 1/2 *)
Definition vdp_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; (1#2)%Q * (1%Q - vx * vx) * vy - vx); ivp_y0 := t(0%Q; (1#10)%Q) |}.
Definition lorenz_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (28%Q - vz) - vy; vx * vy - (8#3)%Q * vz);
     ivp_y0 := t(1%Q; 1%Q; 1%Q) |}.

(* Lorenz with z replaced by z + 27, where the balls grow more slowly, from a point on the attractor *)
Definition butterfly_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (1%Q - vz) - vy; vx * vy - (8#3)%Q * vz - 72%Q);
     ivp_y0 := t((-11)%Q; (-2)%Q; 12%Q) |}.

(* complex: y' = i y, and y1' = i y2, y2' = (i - 1/4) y1 *)
Definition gi : PolyExpr GQ := PConst (mkGQ 0 1).
Definition rot_ivp : APIVP (C := GQ) := {| ivp_rhs := t(gi * vx); ivp_y0 := t(mkGQ 1 0) |}.
Definition spiral_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(gi * vy; PConst (mkGQ (-1#4) 1) * vx); ivp_y0 := t(mkGQ 1 0; mkGQ 0 (1#2)) |}.

(* a system: the solver of order N at precision w with step sizes 2^-j h_max, and
   the run of choose_steps with order N *)
Record system := { name : string; solver_of : nat -> Z -> Z -> solver;
                   endpoint_of : nat -> Q -> nat -> Z -> Z * nat * Q * list (Z * Z) }.
Definition real_system (n : string) {d} (ivp : APIVP (C := Qr) (d := S d)) := {| name := n;
  solver_of N := let D := prepare (E := BR) ivp N in make_solver (Bt := ball) D;
  endpoint_of N := let D := prepare (E := BR) ivp N in endpoint_row (Bt := ball) D |}.
Definition complex_system (n : string) {d} (ivp : APIVP (C := GQ) (d := S d)) := {| name := n;
  solver_of N := let D := prepare (E := @cx BRealConstructive) ivp N in make_solver (Bt := cball) D;
  endpoint_of N := let D := prepare (E := @cx BRealConstructive) ivp N in endpoint_row (Bt := cball) D |}.

Definition systems : list system := [
  real_system "exp" exp_ivp; real_system "tan" tan_ivp; real_system "sincos" sc_ivp; real_system "riccati" riccati_ivp;
  real_system "vdp" vdp_ivp; real_system "lorenz" lorenz_ivp; real_system "butterfly" butterfly_ivp;
  complex_system "rot" rot_ivp; complex_system "spiral" spiral_ivp ].
