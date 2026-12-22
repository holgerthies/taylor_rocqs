(* The ball solver for extraction: a run at a fixed precision, one step at a time, so that long
   runs can be written to a file while they are computed.  The runs are runs of ballstep.v
   (iter_run), hence sound by run_sound. *)
From Stdlib Require Import ZArith QArith Qround List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import algebra tuple polynomial polyivp ball algebraball ballstep ballsolver ballreal.
Require Import complex complexball complexreach.
Import ListNotations.

(* a ball as real balls: midpoint and radius of each real part, in units 2^-w *)
Class BallParts (Bt : Type) := { parts : nat; ball_parts : Bt -> list (Z * Z) }.
#[global] Instance real_ball_parts : BallParts ball := {| parts := 1; ball_parts b := [(m b, e b)] |}.
#[global] Instance complex_ball_parts : BallParts cball := {| parts := 2; ball_parts b := [(cr b, ce b); (ci b, ce b)] |}.

(* a state is the ball vector; next g takes a step with truncation error at most 2^-(s+g)
   and gives its size 2^-s, where g may change from step to step; row gives for each real part of each component the midpoint, the radius and the midpoint of the derivative *)
Record solver := { state : Type; nparts : nat; init : state; next : Z -> state -> option (Z * state); row : state -> list Z }.

Section Solver.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt}
  `{BO : BallOps Bt} `{BP : BallParts Bt}.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := E) ivp Nmax).

(* the largest step 2^-s with truncation error at most 2^-(s+g) *)
Definition next_step w N (p : (@mpoly Bt (S d))^(S d)) F (g : Z) (y : Bt^(S d)) : option (Z * Bt^(S d)) :=
  let k := weight_exp w y in
  let r := radius w k p y in
  let '(s, tr) := shrink g N k r (Z.log2_up (Qceiling (4 * r)%Q)) (Z.to_nat w) in
  match step_at w r tr F N s y with Some y' => Some (s, y') | None => None end.

Lemma next_step_run w N p F g y s y' : next_step w N p F g y = Some (s, y') -> step w p F N s y = Some y'.
Proof.
  unfold next_step. cbv zeta. rewrite shrink_trunc. set (s' := fst _). intros Hs.
  change (step_at w _ _ F N s' y) with (step w p F N s' y) in Hs.
  destruct (step w p F N s' y) eqn:St; [|discriminate]. injection Hs as <- <-. exact St.
Qed.

(* the derivative p(y) at a point y, for drawing the curve between the points *)
Definition slope w (p : (@mpoly Bt (S d))^(S d)) (y : Bt^(S d)) : list Bt :=
  map (fun q => @eval_tuple Bt (bt_setoid) (bt_rawRing w) _ q y) (proj1_sig p).

Definition solver_with w (p : (@mpoly Bt (S d))^(S d)) (F : (list (@mpoly Bt (S d)))^(S d)) : solver :=
  {| state := Bt^(S d); nparts := parts; init := ball_y0 D w; next := next_step w Nmax p F;
     row y := flat_map (fun '((c, r), (v, _)) => [c; r; v])
       (combine (flat_map ball_parts (proj1_sig y)) (flat_map ball_parts (slope w p y))) |}.

Definition make_solver w : solver := solver_with w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)).

(* the steps for the list gs of guards *)
Fixpoint iter (S : solver) (gs : list Z) (y : state S) : option (list Z * state S) :=
  match gs with [] => Some ([], y) | g :: gs' =>
    match next S g y with
    | Some (s, y') => match iter S gs' y' with Some (ss, r) => Some (s :: ss, r) | None => None end
    | None => None end end.

Lemma iter_run w gs : forall y ss r, iter (make_solver w) gs y = Some (ss, r) ->
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d (Fis_at D Nmax)) Nmax ss y = Some r.
Proof.
  induction gs as [|g gs IH]; intros y ss r I; cbn [iter] in I; [injection I as <- <-; reflexivity|].
  destruct next as [[s y']|] eqn:S' in I; [|discriminate]. apply next_step_run in S'.
  destruct iter as [[ss' r']|] eqn:I' in I; [|discriminate].
  injection I as <- <-. cbn [run]. rewrite S'. apply IH, I'.
Qed.

(* the result of solve: precision, number of steps, time, final balls *)
Definition endpoint_row (T : Q) (k : nat) (wmax : Z) : Z * nat * Q * list (Z * Z) :=
  let '(w, l) := solve (Bt := Bt) D T k wmax in
  (w, length l, time (map fst l), flat_map ball_parts (proj1_sig (last_ball (ball_y0 D w) l))).
End Solver.
