(* Formal solutions over the natural numbers, computed by the Taylor map
   tau(p)_n = eps(D^n p) (formalsolution.v).  The coefficients are the derivatives
   y^(n)(0), i.e. the Hurwitz coefficients of the solution. *)
From Stdlib Require Import List.
Import ListNotations.
Require Import algebra combinatorics tuple polynomial formalsolution.
Open Scope algebra_scope.

(* the coordinate x of the univariate polynomials *)
Definition x_var : @mpoly nat 1 := [0; 1].

(* the first n coefficients of the formal solution *)
Definition solution_coefficients (F : (@mpoly nat 1)^1) (y0 : nat) (n : nat) : list nat :=
  map (taylor_map (time_deriv F) (eval_at t(y0)) x_var) (seq 0 n).

(* y' = 1 + y^2, y(0) = 0: y = tan t, the coefficients are the tangent numbers *)
Example tangent_numbers :
  solution_coefficients t([1; 0; 1]) 0 10 = [0; 1; 0; 2; 0; 16; 0; 272; 0; 7936].
Proof. vm_compute. reflexivity. Qed.

(* y' = y^2, y(0) = 1: y = 1 / (1 - t), the coefficients are n! *)
Example factorials :
  solution_coefficients t([0; 0; 1]) 1 8 = [1; 1; 2; 6; 24; 120; 720; 5040].
Proof. vm_compute. reflexivity. Qed.
