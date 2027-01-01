(* The systems for the extracted ball solver (solver/streaming.v), defined in
   theories/examples/testsystems.v.  main.ml runs them. *)
From Stdlib Require Import String ZArith QArith List.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlNativeString ExtrOcamlZBigInt.
Require Import tuple polyivp complex ball ballreals ballsolver real_solver complexball streaming output testsystems coefficients complex_solver.
Import ListNotations.
Open Scope poly_scope.
Open Scope string_scope.

(* a system: the solver of order N at precision w with step sizes 2^-j h_max, and
   the run of choose_steps with order N *)
Record system := { name : string; solver_of : nat -> Z -> Z -> solver;
                   endpoint_of : nat -> Q -> nat -> Z -> nat * Z * nat * Q * list (Z * Z) }.
Definition real_system (n : string) {d} (ivp : APIVP (C := Qr) (d := S d)) := {| name := n;
  solver_of N := let D := prepare (E := BR) ivp in make_solver (Bt := ball) D N;
  endpoint_of N T := let D := prepare (E := BR) ivp in endpoint_row (Bt := ball) D T N |}.
Definition complex_system (n : string) {d} (ivp : APIVP (C := GQ) (d := S d)) := {| name := n;
  solver_of N := let D := prepare (E := @cx BRealConstructive) ivp in make_solver (Bt := cball) D N;
  endpoint_of N T := let D := prepare (E := @cx BRealConstructive) ivp in endpoint_row (Bt := cball) D T N |}.

Definition systems : list system := [
  real_system "exp" exp_ivp; real_system "ric" ric_ivp; real_system "osc" osc_ivp; real_system "vdp" vdp_ivp;
  real_system "lorenz" lorenz_ivp; complex_system "clin" clin_ivp;
  real_system "decay" decay_ivp; real_system "square" square_ivp; real_system "logistic" logistic_ivp;
  real_system "lv" lv_ivp; real_system "lorenz2" lorenz2_ivp; real_system "lorenz1" lorenz1_ivp;
  real_system "vdp2" vdp2_ivp; real_system "vdp3" vdp3_ivp; real_system "vdp10" vdp10_ivp;
  real_system "blow" blow_ivp; real_system "coop" coop_ivp; real_system "painleve" painleve_ivp; real_system "waves" waves_ivp;
  real_system "collision" collision_ivp; real_system "vdpback" vdpback_ivp; real_system "heatblow" heatblow_ivp; real_system "butterfly" butterfly_ivp; real_system "figure8" figure8_ivp;
  real_system "laub" laub_ivp; real_system "cvdp1" cvdp1_ivp; real_system "cvdp2" cvdp2_ivp; real_system "cvdp3" cvdp3_ivp;
  real_system "robe" robe_ivp; real_system "robe2" robe2_ivp; real_system "robe3" robe3_ivp; real_system "quad" quad_ivp; real_system "quad2" quad2_ivp; complex_system "rot" rot_ivp; real_system "lovo" lovo_ivp;
  real_system "a1" a1_ivp; real_system "a2" a2_ivp; real_system "a3" a3_ivp; real_system "a4" a4_ivp; real_system "a5" a5_ivp; real_system "b1" b1_ivp; real_system "b2" b2_ivp; real_system "b3" b3_ivp; real_system "b4" b4_ivp; real_system "b5" b5_ivp; real_system "c1" c1_ivp; real_system "c2" c2_ivp; real_system "c3" c3_ivp; real_system "c4" c4_ivp; real_system "c5" c5_ivp; real_system "d1" d1_ivp; real_system "d2" d2_ivp; real_system "d3" d3_ivp; real_system "d4" d4_ivp; real_system "d5" d5_ivp; real_system "e1" e1_ivp; real_system "e2" e2_ivp; real_system "e3" e3_ivp; real_system "e4" e4_ivp; real_system "e5" e5_ivp ].

(* n digits of the first component at time 1 *)
Definition constant (name : string) {d} (ivp : APIVP (C := Qr) (d := S d)) : string * (nat -> Q * Q) :=
  (name, fun n => digits n (nth 0 (snd (endpoint_at (prepare (E := BR) ivp) 1 100 (Z.to_nat 100000) 1000)) czero)).
Definition constants := [
  constant "exp" exp_ivp; constant "pi" pi_ivp; constant "ipower" ipower_ivp; constant "ln2" ln2_ivp;
  constant "sqrt2" sqrt2_ivp; constant "omega" omega_ivp; constant "catalan" catalan_ivp ].
