(** Three bodies that follow each other on a figure-eight (FIGURE8 in the paper) **)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp coefficients complex ballreals real_solver complexball existence plotting.
Open Scope Q_scope.
Open Scope poly_scope.

(* limits for the solver *)
Definition max_order := 100%nat.
Definition max_steps := Z.to_nat 100000.
Definition max_bits := 200%Z.

(* differences of the positions: a = r2 - r1, b = r3 - r1, c = r3 - r2 *)
Abbreviation a1 := (PVar 0).
Abbreviation a2 := (PVar 1).
Abbreviation b1 := (PVar 2).
Abbreviation b2 := (PVar 3).
Abbreviation c1 := (PVar 4).
Abbreviation c2 := (PVar 5).
(* their derivatives: u = a', v = b', w = c' *)
Abbreviation u1 := (PVar 6).
Abbreviation u2 := (PVar 7).
Abbreviation v1 := (PVar 8).
Abbreviation v2 := (PVar 9).
Abbreviation w1 := (PVar 10).
Abbreviation w2 := (PVar 11).
(* inverse distances: p = 1/|a|, q = 1/|b|, s = 1/|c| *)
Abbreviation p := (PVar 12).
Abbreviation q := (PVar 13).
Abbreviation s := (PVar 14).

(* a'' = s^3 c - q^3 b - 2 p^3 a and p' = - p^3 (a . a'), similarly for the others *)
Definition figure8_rhs : tuple 15 (PolyExpr Qr) := t(
  u1; u2; v1; v2; w1; w2;
  s^3 * c1 - q^3 * b1 - 2 * p^3 * a1;
  s^3 * c2 - q^3 * b2 - 2 * p^3 * a2;
  - p^3 * a1 - 2 * q^3 * b1 - s^3 * c1;
  - p^3 * a2 - 2 * q^3 * b2 - s^3 * c2;
  p^3 * a1 - q^3 * b1 - 2 * s^3 * c1;
  p^3 * a2 - q^3 * b2 - 2 * s^3 * c2;
  - p^3 * (a1 * u1 + a2 * u2);
  - q^3 * (b1 * v1 + b2 * v2);
  - s^3 * (c1 * w1 + c2 * w2)).

(* the bodies start at r1 = (x0, y0), r2 = - r1 and r3 = 0, with |r1| = 1 *)
Definition x0 : Q := 24619311 # 25380689.
Definition y0 : Q := -6170000 # 25380689.
Definition figure8_y0 : tuple 15 Qr := t(
  (-2 * x0)%Q; (-2 * y0)%Q; (- x0)%Q; (- y0)%Q; x0; y0;
  0; 0; -1.3986; -1.2971; -1.3986; -1.2971;
  0.5; 1; 1).

Definition figure8 := real_pivp figure8_rhs figure8_y0.

(* bodies computes the positions from the differences *)
Goal True.
plot_fast (bodies (solution figure8 1 max_order max_steps max_bits)).
(* the picture in the paper, a full period, takes about 10 minutes *)
(* plot_fast (bodies (solution figure8 6.3259 max_order max_steps max_bits)). *)
exact I.
Qed.
