(* The systems for the extracted ball solver (solver/streaming.v), defined in
   theories/examples/testsystems.v.  main.ml runs them. *)
From Stdlib Require Import String ZArith QArith List.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlNativeString ExtrOcamlZBigInt.
Require Import tuple polyivp complex ball ballreals ballsolver real_solver complexball streaming testsystems coefficients complex_solver.
Import ListNotations.
Open Scope poly_scope.
Open Scope string_scope.

(* a system: the solver of order N at precision w with step sizes 2^-j h_max, and
   the run of choose_steps with order N *)
Record system := { name : string; solver_of : nat -> Z -> Z -> solver;
                   endpoint_of : nat -> Q -> nat -> Z -> nat * Z * nat * Q * list (Z * Z) }.
Definition real_system (n : string) {d} (ivp : APIVP (C := Qr) (d := S d)) := {| name := n;
  solver_of N := let D := prepare (E := BR) ivp N in make_solver (Bt := ball) D;
  endpoint_of N := let D := prepare (E := BR) ivp N in endpoint_row (Bt := ball) D |}.
Definition complex_system (n : string) {d} (ivp : APIVP (C := GQ) (d := S d)) := {| name := n;
  solver_of N := let D := prepare (E := @cx BRealConstructive) ivp N in make_solver (Bt := cball) D;
  endpoint_of N := let D := prepare (E := @cx BRealConstructive) ivp N in endpoint_row (Bt := cball) D |}.

Definition systems : list system := [
  real_system "exp" exp_ivp; real_system "ric" ric_ivp; real_system "osc" osc_ivp; real_system "vdp" vdp_ivp;
  real_system "lorenz" lorenz_ivp; complex_system "clin" clin_ivp;
  real_system "decay" decay_ivp; real_system "square" square_ivp; real_system "logistic" logistic_ivp;
  real_system "lv" lv_ivp; real_system "lorenz2" lorenz2_ivp; real_system "lorenz3" lorenz3_ivp;
  real_system "vdp2" vdp2_ivp; real_system "vdp3" vdp3_ivp;
  real_system "blow" blow_ivp; real_system "butterfly" butterfly_ivp; real_system "figure8" figure8_ivp;
  real_system "laub" laub_ivp; real_system "cvdp1" cvdp1_ivp; real_system "cvdp2" cvdp2_ivp; real_system "robe" robe_ivp; real_system "quad" quad_ivp; real_system "quad2" quad2_ivp; complex_system "rot" rot_ivp ].
