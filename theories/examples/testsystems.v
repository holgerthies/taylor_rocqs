(* The initial value problems of the examples and benchmarks.  An IVP is a tuple of polynomials
   in vx, vy, vz (the first three variables) with the tuple of initial values. *)
From Stdlib Require Import ZArith QArith.
Require Import tuple polyivp coefficients.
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

(** * Further problems of the ARCH-COMP reports (Geretti et al., 2021), from the centres of the
    initial sets *)

(* LAUB: the model of enzymatic activities by Laub and Loomis, until time 20 *)
Definition laub_ivp : APIVP (C := Qr) :=
  let x i := PVar (pred i) in
  {| ivp_rhs := t((7#5)%Q * x 3%nat - (9#10)%Q * x 1%nat;
       (5#2)%Q * x 5%nat - (3#2)%Q * x 2%nat;
       (3#5)%Q * x 7%nat - (4#5)%Q * (x 2%nat * x 3%nat);
       2%Q - (13#10)%Q * (x 3%nat * x 4%nat);
       (7#10)%Q * x 1%nat - x 4%nat * x 5%nat;
       (3#10)%Q * x 1%nat - (31#10)%Q * x 6%nat;
       (9#5)%Q * x 6%nat - (3#2)%Q * (x 2%nat * x 7%nat));
     ivp_y0 := t((6#5)%Q; (21#20)%Q; (3#2)%Q; (12#5)%Q; 1%Q; (1#10)%Q; (9#20)%Q) |}.

(* two coupled van der Pol oscillators (x1, y1) and (x2, y2) *)
Definition coupled_vanderpol (mu x0 y0 : Q) : APIVP (C := Qr) :=
  let x1 := PVar 0 in let y1 := PVar 1 in let x2 := PVar 2 in let y2 := PVar 3 in
  {| ivp_rhs := t(y1; mu * (1%Q - x1 * x1) * y1 - 2%Q * x1 + x2;
                  y2; mu * (1%Q - x2 * x2) * y2 - 2%Q * x2 + x1);
     ivp_y0 := t(x0; y0; x0; y0) |}.

(* CVDP1, until time 7, and CVDP2, until time 8 *)
Definition cvdp1_ivp := coupled_vanderpol 1 (7#5) (12#5).
Definition cvdp2_ivp := coupled_vanderpol 2 (17#10) (12#5).

(* QUAD: a quadrotor with a controller that lifts it to height 1, until time 5.  The variables
   are the position x, y, z, the velocity u, v, w, the roll and pitch angles phi and theta, and
   the angular rates p, q, r.  To make the system polynomial, the sines and cosines of phi,
   theta and the yaw angle psi, and e = 1 / cos theta are variables as well.  The arguments are
   the initial angular rates; they are 0 in the reports, so that the quadrotor only rises. *)
Definition quadrotor (p0 q0 r0 : Q) : APIVP (C := Qr) :=
  let z := PVar 2 in let u := PVar 3 in let v := PVar 4 in let w := PVar 5 in
  let phi := PVar 6 in let theta := PVar 7 in let p := PVar 8 in let q := PVar 9 in let r := PVar 10 in
  let s1 := PVar 11 in let c1 := PVar 12 in let s2 := PVar 13 in let c2 := PVar 14 in
  let s3 := PVar 15 in let c3 := PVar 16 in let e := PVar 17 in
  let g := (981#100)%Q in
  let psi' := e * (s1 * q + c1 * r) in let phi' := p + s2 * psi' in let theta' := c1 * q - s1 * r in
  {| ivp_rhs := t(c2 * c3 * u + (s1 * s2 * c3 - c1 * s3) * v + (c1 * s2 * c3 + s1 * s3) * w;
       c2 * s3 * u + (s1 * s2 * s3 + c1 * c3) * v + (c1 * s2 * s3 - s1 * c3) * w;
       s2 * u - s1 * c2 * v - c1 * c2 * w;
       r * v - q * w - g * s2;
       p * w - r * u + g * (c2 * s1);
       q * u - p * v + g * (c2 * c1) - g + (50#7)%Q * (z - 1%Q) - (15#7)%Q * w;
       phi'; theta';
       - ((25#27)%Q * (q * r)) - (500#27)%Q * (phi + p);
       (25#27)%Q * (p * r) - (500#27)%Q * (theta + q);
       0%Q;
       c1 * phi'; - (s1 * phi'); c2 * theta'; - (s2 * theta'); c3 * psi'; - (s3 * psi');
       e * e * s2 * theta');
     ivp_y0 := t(0%Q; 0%Q; 0%Q; 0%Q; 0%Q; 0%Q; 0%Q; 0%Q; p0; q0; r0; 0%Q; 1%Q; 0%Q; 1%Q; 0%Q; 1%Q; 1%Q) |}.
Definition quad_ivp := quadrotor 0 0 0.
Definition quad2_ivp := quadrotor 1 1 1.

(* ROBE: the chemical reaction of Robertson, a stiff system, until time 40 *)
Definition robe_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(100%Q * (vy * vz) - (2#5)%Q * vx;
       (2#5)%Q * vx - 100%Q * (vy * vz) - 1000%Q * (vy * vy);
       1000%Q * (vy * vy));
     ivp_y0 := t(1%Q; 0%Q; 0%Q) |}.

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

(* FIGURE8: three bodies of mass 1 that follow each other on a curve in the form of an eight
   (Chenciner and Montgomery, 2000), with period about 6.3259.  The variables are the
   differences a = r2 - r1, b = r3 - r1, c = r3 - r2 of the positions, the differences of the
   velocities a', b', c' in the same order, and p = 1/|a|, q = 1/|b|, s = 1/|c|, so that
     a'' = s^3 c - q^3 b - 2 p^3 a,   p' = - p^3 (a . a'),   and similarly for the others.
   Initially r1 = (x, y), r2 = - r1 and r3 = 0, where x^2 + y^2 = 1. *)
Definition figure8_ivp : APIVP (C := Qr) :=
  let a i := PVar i in let b i := PVar (2 + i) in let c i := PVar (4 + i) in
  let a' i := PVar (6 + i) in let b' i := PVar (8 + i) in let c' i := PVar (10 + i) in
  let p := PVar 12 in let q := PVar 13 in let s := PVar 14 in
  let A i := p * p * p * a i in let B i := q * q * q * b i in let C i := s * s * s * c i in
  let x := Qred (24619311 # 25380689) in let y := Qred (- 6170000 # 25380689) in
  let v1 := (- 6993 # 5000)%Q in let v2 := (- 12971 # 10000)%Q in
  {| ivp_rhs := t(a' 0%nat; a' 1%nat; b' 0%nat; b' 1%nat; c' 0%nat; c' 1%nat;
       C 0%nat - B 0%nat - 2%Q * A 0%nat; C 1%nat - B 1%nat - 2%Q * A 1%nat;
       - A 0%nat - 2%Q * B 0%nat - C 0%nat; - A 1%nat - 2%Q * B 1%nat - C 1%nat;
       A 0%nat - B 0%nat - 2%Q * C 0%nat; A 1%nat - B 1%nat - 2%Q * C 1%nat;
       - (p * p * p * (a 0%nat * a' 0%nat + a 1%nat * a' 1%nat));
       - (q * q * q * (b 0%nat * b' 0%nat + b 1%nat * b' 1%nat));
       - (s * s * s * (c 0%nat * c' 0%nat + c 1%nat * c' 1%nat)));
     ivp_y0 := t(Qred (-2 * x); Qred (-2 * y); Qred (- x); Qred (- y); x; y;
       0%Q; 0%Q; v1; v2; v1; v2; (1#2)%Q; 1%Q; 1%Q) |}.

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
