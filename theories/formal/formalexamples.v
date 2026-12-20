(* Formal solutions over the natural numbers, computed by the Taylor map
   tau(p)_n = eps(D^n p) (formalsolution.v).  The coefficients are the derivatives
   y^(n)(0), i.e. the Hurwitz coefficients of the solution. *)
From Stdlib Require Import List.
Import ListNotations.
Require Import algebra combinatorics tuple polynomial liederiv formalsolution polyivp.
Open Scope algebra_scope.

(* the coordinate x of the univariate polynomials *)
Definition x_var : @mpoly nat 1 := [0; 1].

(* the coefficients of the formal solution up to order n: the polynomials x, L_F x,
   L_F^2 x, ... are computed once, each from the previous one, and evaluated at y0 *)
Definition coefficients (F : (@mpoly nat 1)^1) (y0 : nat) (n : nat) : list nat :=
  solution_coefficients (lie_deriv F) (eval_at t(y0)) x_var n.

(* y' = 1 + y^2, y(0) = 0: y = tan t, the coefficients are the tangent numbers *)
Example tangent_numbers :
  coefficients t([1; 0; 1]) 0 9 = [0; 1; 0; 2; 0; 16; 0; 272; 0; 7936].
Proof. vm_compute. reflexivity. Qed.

(* y' = y^2, y(0) = 1: y = 1 / (1 - t), the coefficients are n! *)
Example factorials :
  coefficients t([0; 0; 1]) 1 7 = [1; 1; 2; 6; 24; 120; 720; 5040].
Proof. vm_compute. reflexivity. Qed.
