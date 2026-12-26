(* The initial value problems of the examples and benchmarks.  An IVP is a tuple of polynomials
   in vx, vy, vz (the first three variables) with the tuple of initial values. *)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp complex ballreal complexball.
Local Open Scope poly_scope.

(** * The test systems *)

(* EXP: y' = y, y(0) = 1, with solution e^t *)
Definition exp_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vx);
     ivp_y0 := t(1%Q) |}.

(* RIC: y' = 1 + y^2, y(0) = 0, with solution tan t, which exists until pi/2 *)
Definition ric_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(QrConst 1%Q + vx * vx);
     ivp_y0 := t(0%Q) |}.

(* OSC: x' = y, y' = -x, with solution (sin t, cos t) *)
Definition osc_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; - vx);
     ivp_y0 := t(0%Q; 1%Q) |}.

(* the van der Pol oscillator x' = y, y' = mu (1 - x^2) y - x *)
Definition vanderpol (mu x0 y0 : Q) : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; QrConst mu * (1%Q - vx * vx) * vy - vx);
     ivp_y0 := t(x0; y0) |}.

(* VDP *)
Definition vdp_ivp := vanderpol (1#2) 0 (1#10).

(* the Lorenz system x' = 10 (y - x), y' = x (28 - z) - y, z' = x y - 8/3 z *)
Definition lorenz (x0 y0 z0 : Q) : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (28%Q - vz) - vy; vx * vy - (8#3)%Q * vz);
     ivp_y0 := t(x0; y0; z0) |}.

(* LORENZ *)
Definition lorenz_ivp := lorenz 1 1 1.

Definition gi : PolyExpr GQ := PConst (mkGQ 0 1).

(* CLIN: the complex linear system x' = i y, y' = (i - 1/4) x *)
Definition clin_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(gi * vy; PConst (mkGQ (-1#4) 1) * vx);
     ivp_y0 := t(mkGQ 1 0; mkGQ 0 (1#2)) |}.

(** * Problems of Lin and Stadtherr, Validated solutions of initial value problems for
    parametric ODEs, Applied Numerical Mathematics 57 (2007), at the centres of their
    parameter intervals *)

(* DECAY: y' = -5 y *)
Definition decay_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((-5)%Q * vx);
     ivp_y0 := t(1%Q) |}.

(* SQUARE: y' = -5 y^2, with solution 1 / (1 + 5 t) *)
Definition square_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((-5)%Q * vx * vx);
     ivp_y0 := t(1%Q) |}.

(* LOGISTIC *)
Definition logistic_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((99#20)%Q * vx * (1%Q - vx));
     ivp_y0 := t((1#2)%Q) |}.

(* LV: Lotka-Volterra *)
Definition lv_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(3%Q * vx * (1%Q - vy); vy * (vx - 1%Q));
     ivp_y0 := t((6#5)%Q; (11#10)%Q) |}.

(* LORENZ2 *)
Definition lorenz2_ivp := lorenz 10 10 10.

(** * Problem of Nedialkov, Interval Tools for ODEs and DAEs, SCAN 2006 *)

(* LORENZ3 *)
Definition lorenz3_ivp := lorenz 15 15 36.

(** * The van der Pol problems of the ARCH-COMP reports (Immler et al., 2019), from the
    centres of the initial sets *)

(* VDP2, until time 7 *)
Definition vdp2_ivp := vanderpol 1 (7#5) (12#5).

(* VDP3, until time 8 *)
Definition vdp3_ivp := vanderpol 2 (17#10) (12#5).

(** * Further examples *)

(* y' = t^2 + y^2, y(0) = 0 as the autonomous system x' = 1, y' = x^2 + y^2, whose solution
   exists until about 2.00315 *)
Definition blow_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(QrConst 1%Q; vx * vx + vy * vy);
     ivp_y0 := t(0%Q; 0%Q) |}.

(* LORENZ3 with z replaced by z + 27, where the balls grow more slowly *)
Definition butterfly_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (1%Q - vz) - vy; vx * vy - (8#3)%Q * vz - 72%Q);
     ivp_y0 := t(15%Q; 15%Q; 9%Q) |}.

(* the complex equation y' = i y, y(0) = 1, with solution e^(it) *)
Definition rot_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(gi * vx);
     ivp_y0 := t(mkGQ 1 0) |}.

(* CUBIC: y' = y^3, y(0) = 1, with solution 1 / sqrt (1 - 2 t), for complex time t; the
   solution has a branch point at t = 1/2 *)
Definition cubic_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(vx * vx * vx);
     ivp_y0 := t(mkGQ 1 0) |}.

(* the line segments of two paths from 0 to 1, over (1 + i) / 2 and over (1 - i) / 2 *)
Definition upper_path : list GQ := (mkGQ (1#2) (1#2) :: mkGQ (1#2) (-1#2) :: nil)%list.
Definition lower_path : list GQ := (mkGQ (1#2) (-1#2) :: mkGQ (1#2) (1#2) :: nil)%list.
