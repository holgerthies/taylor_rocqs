(*
   The solver as a step function, for extraction

   Long runs can be written to a file while they are computed.

   Definitions:
     BallParts Bt == the real parts of a ball as pairs of midpoint and radius
     solver == an initial state, a step function next, and the numbers to print for a
         state
     make_solver D Nmax w j == the solver at the precision w, with order Nmax and step sizes
         2^-j h_max
     iter S n y == n steps from y, with their exponents
     endpoint_row D T Nmax k wmax == number of attempts, precision, number of steps, time and
         final balls of solve

   Main results:
     iter_run : n steps of make_solver are a run (ballstep.v), hence sound by run_sound
*)
From Stdlib Require Import ZArith QArith Qround List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra mpolynomial polyivp ball ballstep ballsolver.
Require Import complexball.
Import ListNotations.

Class BallParts (Bt : Type) := { parts : nat; ball_parts : Bt -> list (Z * Z) }.
#[global] Instance real_ball_parts : BallParts ball := {| parts := 1; ball_parts b := [(m b, e b)] |}.
#[global] Instance complex_ball_parts : BallParts cball := {| parts := 2; ball_parts b := [(cr b, ce b); (ci b, ce b)] |}.

Record solver := { state : Type; nparts : nat; init : state; next : state -> option (Z * state); row : state -> list Z }.

Section Solver.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt}
  `{BO : BallOps Bt} `{BP : BallParts Bt}.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} (D : ivp_data (E := E) ivp).

Definition solver_with Nmax w (j : Z) (p : (@mpoly Bt (S d))^(S d)) (F : nat -> Bt^(S d) -> list (list Bt)) : solver :=
  {| state := Bt^(S d); nparts := parts; init := ball_y0 D w; next := next_step p F w Nmax j;
     row y := flat_map (fun '(c, r) => [c; r]) (flat_map ball_parts (proj1_sig y)) |}.

Definition make_solver Nmax w j : solver := solver_with Nmax w j (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)).

Fixpoint iter (S : solver) (n : nat) (y : state S) : option (list Z * state S) :=
  match n with O => Some ([], y) | S n' =>
    match next S y with
    | Some (s, y') => match iter S n' y' with Some (steps, r) => Some (s :: steps, r) | None => None end
    | None => None end end.

Lemma iter_run Nmax w j n : forall y steps r, iter (make_solver Nmax w j) n y = Some (steps, r) ->
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_coeffs w d ivp.(ivp_rhs)) (const_order Nmax steps) y = Some r.
Proof.
  induction n as [|n IH]; intros y steps r I; cbn [iter] in I; [injection I as <- <-; reflexivity|].
  destruct next as [[s y']|] eqn:S' in I; [|discriminate]. apply next_step_run, proj2 in S'.
  destruct iter as [[ss' r']|] eqn:I' in I; [|discriminate].
  injection I as <- <-. cbn [const_order map run]. rewrite S'. apply IH, I'.
Qed.

Definition endpoint_row (T : Q) (Nmax k : nat) (wmax : Z) : nat * Z * nat * Q * list (Z * Z) :=
  let '(w, l) := solve (Bt := Bt) D T Nmax k wmax in
  (attempts wmax w, w, length l, time (map fst l), flat_map ball_parts (proj1_sig (last_ball (ball_y0 D w) l))).
End Solver.
