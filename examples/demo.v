(** Demo for the IVP solver **)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball ballsolver existence plotting fast_arithmetic.
Import ListNotations.
Open Scope Q_scope.
Open Scope poly_scope.

(* the numbers used in computations inside Rocq: Z and Q, or with fast_arithmetic
   machine integers, which is faster but adds the axioms of these integers to the proofs *)
#[local] Existing Instance fast_arithmetic.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := 5000%nat.
Definition max_bits := 100%Z.

Abbreviation x := (PVar 0).
Abbreviation y := (PVar 1).

(** Part 1: Trajectories **)

(* right-hand side and initial value *)
Definition predator_prey := real_pivp t(x * (1 - y); y * (x - 1)) t(0.5; 0.5).

(* enclosures until time 2, every 16th step is printed *)
Eval native_compute in table predator_prey 2 max_order max_steps max_bits 16.

(* plot computes in Rocq, plot_fast with extracted OCaml code. Both need python3 with
   numpy and matplotlib, and SetPlotPython "/path/to/python3". selects another one *)
Goal True.
plot (solution predator_prey 2 max_order max_steps max_bits).
plot_fast (solution predator_prey 14 max_order max_steps max_bits).
(* plot can also use local definitions *)
pose (T := 3).
plot (solution predator_prey T max_order max_steps max_bits).
exact I.
Qed.

(** Part 2: Exact real numbers **)

Definition growth := real_pivp t(x) t(1).

(* the solution at time 1 *)
Definition e : BR := nth 0 (snd (endpoint growth 1 max_order max_steps max_bits)) czero.

(* 5 and 15 digits *)
Eval native_compute in digits 5 e.
Eval native_compute in digits 15 e.

(* a proof that e lies in a given interval. Here 5 digits are enough to check it *)
Theorem e_bounds : within e (2.718, 2.719).
Proof. apply (digits_within 5); native_compute; discriminate. Qed.

Abbreviation z := (PVar 2).
Abbreviation u := (PVar 3).
Abbreviation v := (PVar 4).

(* i^i = exp(-pi/2) is a real number, with y = 1/(1+t^2), z = t/(1+t^2) *)
Definition i_power := real_pivp t(-(2) * x * y; -(2) * y * z; y * y - z * z) t(1; 1; 0).

(* endpoint_at stops exactly at time 1 *)
Definition i_to_the_i : BR := nth 0 (snd (endpoint_at i_power 1 max_order max_steps max_bits)) czero.
Eval native_compute in digits 5 i_to_the_i.

(* Catalan's constant 1 - 1/3^2 + 1/5^2 - 1/7^2 + ..., not known to be irrational,
   with y = 2 ln(1+t) - ln(1+t^2)/2, z = 1/(1+t^2), u = t/(1+t^2), v = 1/(1+t) *)
Definition catalan_ivp := real_pivp
  t(2 * y * z; 2 * v - u; -(2) * z * u; z * z - u * u; -(v * v)) t(0; 0; 1; 0; 1).
Definition catalan : BR := nth 0 (snd (endpoint_at catalan_ivp 1 max_order max_steps max_bits)) czero.
Eval native_compute in digits 5 catalan.

(* digits_fast computes with extracted OCaml code *)
Goal True.
digits_fast 50 catalan.
digits_fast 100 e.
exact I.
Qed.

(** Part 3: Blow-up **)

(* the solution tan t blows up at pi/2 = 1.57... *)
Definition riccati := real_pivp t(1 + x^2) t(0).

Goal True.
plot_fast (solution riccati 1.5 max_order max_steps max_bits).
exact I.
Qed.

(* there is a solution on [0, 1.5], proved by running the solver *)
Theorem no_blowup_until_1_5 : { s & is_solution riccati 1.5 s }.
Proof. apply (run_solution riccati 1.5 max_order max_steps max_bits). native_compute. reflexivity. Qed.

Print Assumptions no_blowup_until_1_5.

(** Part 4: Complex numbers **)

(* GQ: Gaussian rationals a + b i *)
Notation "a +i b" := (mkGQ a b) (at level 50).
Abbreviation i := (PConst (0 +i 1)).
Notation "4" := (PConst (4 +i 0)) : poly_scope.
Notation "5" := (PConst (5 +i 0)) : poly_scope.

Definition star := complex_pivp t(i * x; 5 * i * x - 4 * i * y) t(1 +i 0; 1.5 +i 0).

Goal True.
plot_fast (solution star 6.3 max_order max_steps max_bits).
exact I.
Qed.

(** Part 5: Complex time **)

(* the solution 1 / sqrt (1 - 2t) has a singularity at t = 1/2 *)
Definition cubic := complex_pivp t(x^3) t(1 +i 0).

(* two paths from 0 to 1 around it, given by their corners after 0 *)
Definition above := [0.5 +i 0.5; 1 +i 0].
Definition below := [0.5 +i -0.5; 1 +i 0].

(* 40 bits, order 12, 2^8 steps per segment, ending in i or -i, depending on the path *)
Goal True.
plot_fast (paths cubic 40 12 8 [above; below]).
exact I.
Qed.
