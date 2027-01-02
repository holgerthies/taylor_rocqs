(* The initial value problems of the examples and benchmarks.  An IVP is a tuple of polynomials
   in vx, vy, vz (the first three variables) with the tuple of initial values.  The systems in
   the usual notation, and where they come from, are listed in benchmarks/SYSTEMS.md. A1 to E5
   are the names in DETEST.

   Right-hand sides that are not polynomial are rewritten with additional variables, which come
   after those of the original problem.  In A5 and C5 the variables are scaled, which allows larger
   steps. *)
From Stdlib Require Import ZArith QArith List Qround.
Require Import tuple polyivp coefficients.
Import ListNotations.
Local Open Scope poly_scope.

(** * Linear equations *)

(* EXP: y' = y, y(0) = 1, with solution e^t *)
Definition exp_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vx);
     ivp_y0 := t(1%Q) |}.

(* DECAY: y' = -5 y *)
Definition decay_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((-5)%Q * vx);
     ivp_y0 := t(1%Q) |}.

(* A1: y' = - y *)
Definition a1_ivp : APIVP (C := Qr) := {| ivp_rhs := t(- vx); ivp_y0 := t(1%Q) |}.

(* A3: y' = y cos t, with cos t and sin t *)
Definition a3_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vx * vy; - vz; vy); ivp_y0 := t(1%Q; 1%Q; 0%Q) |}.

(* OSC: x' = y, y' = -x, with solution (sin t, cos t) *)
Definition osc_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; - vx);
     ivp_y0 := t(0%Q; 1%Q) |}.

Definition gi : PolyExpr GQ := PConst (mkGQ 0 1).

(* the complex equation y' = i y, y(0) = 1, with solution e^(it) *)
Definition rot_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(gi * vx);
     ivp_y0 := t(mkGQ 1 0) |}.

(* CLIN: the complex linear system x' = i y, y' = (i - 1/4) x *)
Definition clin_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(gi * vy; PConst (mkGQ (-1#4) 1) * vx);
     ivp_y0 := t(mkGQ 1 0; mkGQ 0 (1#2)) |}.

(* B2: a linear chemical reaction *)
Definition b2_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy - vx; vx - 2%Q * vy + vz; vy - vz); ivp_y0 := t(2%Q; 0%Q; 1%Q) |}.

(* the system y_i' = f i for i < S n with the initial value (1, 0, ..., 0) *)
Definition from_unit (n : nat) (f : nat -> PolyExpr Qr) : APIVP (C := Qr) (d := S n) :=
  {| ivp_rhs := exist _ (map f (seq 0 (S n))) (eq_trans (length_map _ _) (length_seq _ _));
     ivp_y0 := exist _ (toQr 1%Q :: repeat (toQr 0%Q) n) (f_equal S (repeat_length _ _)) |}.

(* C1: a radioactive decay chain *)
Definition c1_ivp := from_unit 9 (fun i => match i with O => - PVar 0 | S j =>
  if Nat.eqb i 9 then PVar j else PVar j - PVar i end).

(* C2: the same with different rates *)
Definition c2_ivp := from_unit 9 (fun i => let q n := QrConst (Z.of_nat n # 1) in match i with O => - PVar 0 | S j =>
  if Nat.eqb i 9 then q i * PVar j else q i * PVar j - q (S i) * PVar i end).

(* C3, C4: the heat equation with 10 and 51 points *)
Definition heat (n : nat) := from_unit n (fun i =>
  let l := (-2)%Q * PVar i in let l := match i with O => l | S j => PVar j + l end in
  if Nat.eqb i n then l else l + PVar (S i)).
Definition c3_ivp := heat 9.
Definition c4_ivp := heat 50.

(** * Nonlinear equations in one variable *)

(* RIC: y' = 1 + y^2, y(0) = 0, with solution tan t, which exists until pi/2 *)
Definition ric_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(QrConst 1%Q + vx * vx);
     ivp_y0 := t(0%Q) |}.

(* y' = t^2 + y^2, y(0) = 0 as the autonomous system x' = 1, y' = x^2 + y^2, whose solution
   exists until about 2.00315 *)
Definition blow_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(QrConst 1%Q; vx * vx + vy * vy);
     ivp_y0 := t(0%Q; 0%Q) |}.

(* SQUARE: y' = -5 y^2, with solution 1 / (1 + 5 t) *)
Definition square_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((-5)%Q * vx * vx);
     ivp_y0 := t(1%Q) |}.

(* A2: y' = - y^3 / 2 *)
Definition a2_ivp : APIVP (C := Qr) := {| ivp_rhs := t((-1#2)%Q * vx * vx * vx); ivp_y0 := t(1%Q) |}.

(* CUBIC: y' = y^3, y(0) = 1, with solution 1 / sqrt (1 - 2 t), for complex time t. The
   solution has a branch point at t = 1/2 *)
Definition cubic_ivp : APIVP (C := GQ) :=
  {| ivp_rhs := t(vx * vx * vx);
     ivp_y0 := t(mkGQ 1 0) |}.

(* two paths from 0 to 1, over (1 + i) / 2 and over (1 - i) / 2, given by their corners after 0 *)
Definition upper_path : list GQ := (mkGQ (1#2) (1#2) :: mkGQ 1 0 :: nil)%list.
Definition lower_path : list GQ := (mkGQ (1#2) (-1#2) :: mkGQ 1 0 :: nil)%list.

(* LOGISTIC *)
Definition logistic_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((99#20)%Q * vx * (1%Q - vx));
     ivp_y0 := t((1#2)%Q) |}.

(* A4: y' = y (20 - y) / 80 *)
Definition a4_ivp : APIVP (C := Qr) := {| ivp_rhs := t((1#80)%Q * vx * (20%Q - vx)); ivp_y0 := t(1%Q) |}.

(* A5: a spiral curve, y' = (y - t) / (y + t), with y / 20, t / 20 and 20 / (y + t) as variables *)
Definition a5_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((1#20)%Q * (vx - vy) * vz; QrConst (1#20)%Q; - ((1#20)%Q * (vz * vz * (1%Q + (vx - vy) * vz))));
     ivp_y0 := t((1#5)%Q; 0%Q; 5%Q) |}.

(** * Van der Pol, Duffing and Lorenz *)

(* the van der Pol oscillator x' = y, y' = mu (1 - x^2) y - x *)
Definition vanderpol (mu x0 y0 : Q) : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; QrConst mu * (1%Q - vx * vx) * vy - vx);
     ivp_y0 := t(x0; y0) |}.

(* VDP *)
Definition vdp_ivp := vanderpol (1#2) 0 (1#10).

(* VDP2, until time 7 *)
Definition vdp2_ivp := vanderpol 1 (7#5) (12#5).

(* VDP3, until time 8, and VDP10, which is stiff *)
Definition vdp3_ivp := vanderpol 2 (17#10) (12#5).
Definition vdp10_ivp := vanderpol 10 2 0.
(* E2: the van der Pol oscillator *)
Definition e2_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; (1%Q - vx * vx) * vy - vx); ivp_y0 := t(2%Q; 0%Q) |}.

(* two coupled van der Pol oscillators (x1, y1) and (x2, y2) *)
Definition coupled_vanderpol (mu x0 y0 : Q) : APIVP (C := Qr) :=
  let x1 := PVar 0 in let y1 := PVar 1 in let x2 := PVar 2 in let y2 := PVar 3 in
  {| ivp_rhs := t(y1; mu * (1%Q - x1 * x1) * y1 - 2%Q * x1 + x2;
                  y2; mu * (1%Q - x2 * x2) * y2 - 2%Q * x2 + x1);
     ivp_y0 := t(x0; y0; x0; y0) |}.

(* CVDP1, until time 7, and CVDP2, until time 8 *)
Definition cvdp1_ivp := coupled_vanderpol 1 (7#5) (12#5).
Definition cvdp2_ivp := coupled_vanderpol 2 (17#10) (12#5).

(* CVDP3: the version of Geretti et al. (2025) for b = 3, from another point of its initial set *)
Definition cvdp3_ivp : APIVP (C := Qr) :=
  let x1 := PVar 0 in let y1 := PVar 1 in let x2 := PVar 2 in let y2 := PVar 3 in
  {| ivp_rhs := t(y1; (1%Q - x1 * x1) * y1 + 3%Q * (x2 - x1) - x1;
                  y2; (1%Q - x2 * x2) * y2 - 3%Q * (x2 - x1) - x2);
     ivp_y0 := t((5#4)%Q; (47#20)%Q; (31#20)%Q; (49#20)%Q) |}.

(* E3: Duffing's equation y'' = y^3 / 6 - y + 2 sin (2.78535 t), with the sine and the cosine *)
Definition e3_ivp : APIVP (C := Qr) := let c := PVar 3 in let om := (278535 # 100000)%Q in
  {| ivp_rhs := t(vy; (1#6)%Q * vx * vx * vx - vx + 2%Q * vz; QrConst om * c; - (QrConst om * vz));
     ivp_y0 := t(0%Q; 0%Q; 0%Q; 1%Q) |}.

(* the Lorenz system x' = 10 (y - x), y' = x (28 - z) - y, z' = x y - 8/3 z *)
Definition lorenz (x0 y0 z0 : Q) : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (28%Q - vz) - vy; vx * vy - (8#3)%Q * vz);
     ivp_y0 := t(x0; y0; z0) |}.

(* LORENZ *)
Definition lorenz_ivp := lorenz 15 15 36.

(* LORENZ1 *)
Definition lorenz1_ivp := lorenz 1 1 1.

(* LORENZ2 *)
Definition lorenz2_ivp := lorenz 10 10 10.

(* LORENZ with z replaced by z + 27, where the balls grow more slowly *)
Definition butterfly_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(10%Q * (vy - vx); vx * (1%Q - vz) - vy; vx * vy - (8#3)%Q * vz - 72%Q);
     ivp_y0 := t(15%Q; 15%Q; 9%Q) |}.

(** * Populations and chemical reactions *)

(* LV: Lotka-Volterra *)
Definition lv_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(3%Q * vx * (1%Q - vy); vy * (vx - 1%Q));
     ivp_y0 := t((6#5)%Q; (11#10)%Q) |}.

(* LOVO: x' = 3 x - 3 x y, y' = x y - y, from ARCH-COMP (2021), without its guards, until time 3.64 *)
Definition lovo_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(3%Q * vx - 3%Q * vx * vy; vx * vy - vy); ivp_y0 := t((13#10)%Q; 1%Q) |}.

(* B1: predator and prey *)
Definition b1_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(2%Q * vx * (1%Q - vy); - (vy * (1%Q - vx))); ivp_y0 := t(1%Q; 3%Q) |}.

(* B3: a nonlinear chemical reaction *)
Definition b3_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(- vx; vx - vy * vy; vy * vy); ivp_y0 := t(1%Q; 0%Q; 0%Q) |}.

(* the chemical reaction of Robertson, a stiff system, until time 40, with the three pairs of
   constants of the reports *)
Definition robertson (b c : Q) : APIVP (C := Qr) :=
  {| ivp_rhs := t(QrConst b * (vy * vz) - (2#5)%Q * vx;
       (2#5)%Q * vx - QrConst b * (vy * vz) - QrConst c * (vy * vy);
       QrConst c * (vy * vy));
     ivp_y0 := t(1%Q; 0%Q; 0%Q) |}.
Definition robe_ivp := robertson 100 1000.
Definition robe2_ivp := robertson 1000 100000.
Definition robe3_ivp := robertson 1000 10000000.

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

(** * Mechanics *)

(* x'' = - x / r^3, y'' = - y / r^3, from (1 - e, 0) with velocity (0, s) for s = sqrt ((1 + e) / (1 - e)).
   As s is irrational, y is replaced by y / s, and only s^2 is left.  The variables are x, y / s,
   their derivatives and u = 1 / r. *)
Definition orbit (e : Q) : APIVP (C := Qr) :=
  let v := PVar 2 in let w := PVar 3 in let u := PVar 4 in let s2 := Qred ((1 + e) / (1 - e)) in
  {| ivp_rhs := t(v; w; - (vx * u ^ 3); - (vy * u ^ 3); - (u ^ 3 * (vx * v + QrConst s2 * vy * w)));
     ivp_y0 := t(Qred (1 - e); 0%Q; 0%Q; 1%Q; Qred (/ (1 - e))) |}.
Definition d1_ivp := orbit (1#10).
Definition d2_ivp := orbit (3#10).
Definition d3_ivp := orbit (5#10).
Definition d4_ivp := orbit (7#10).
Definition d5_ivp := orbit (9#10).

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

(* C5: the motion of the five outer planets, with coordinates x_ij for i < 3 and j < 5,
     x_ij'' = k2 (- (m0 + mass_j) x_ij / r_j^3 + sum_(k <> j) mass_k ((x_ik - x_ij) / d_jk^3 - x_ik / r_k^3)),
   where r_j is the distance of planet j from the sun and d_jk the distance of two planets.
   The variables are x_ij / a_j, 7 x_ij' / a_j, b_j / r_j and s_jk / d_jk with constants a, b, s
   that keep them close to 1 or smaller.  The initial values of the last two are square roots
   and are rounded to 60 digits. *)
Module Planets.
Local Open Scope Q_scope.
Definition k2 := 295912208286 # 10 ^ 11.
Definition m0 := 100000597682 # 10 ^ 11.
Definition mass j := nth j [954786104043 # 10 ^ 15; 285583733151 # 10 ^ 15; 437273164546 # 10 ^ 16;
  517759138449 # 10 ^ 16; 277777777778 # 10 ^ 17] 0.
Definition x0 i j := nth i (nth j [
  [342947415189 # 10 ^ 11; 335386959711 # 10 ^ 11; 135494901715 # 10 ^ 11];
  [664145542550 # 10 ^ 11; 597156957878 # 10 ^ 11; 218231499728 # 10 ^ 11];
  [112630437207 # 10 ^ 10; 146952576794 # 10 ^ 10; 627960525067 # 10 ^ 11];
  [-301552268759 # 10 ^ 10; 165699966404 # 10 ^ 11; 143785752721 # 10 ^ 11];
  [-211238353380 # 10 ^ 10; 284465098142 # 10 ^ 10; 153882659679 # 10 ^ 10]] []) 0.
Definition v0 i j := nth i (nth j [
  [-557160570446 # 10 ^ 12; 505696783289 # 10 ^ 12; 230578543901 # 10 ^ 12];
  [-415570776342 # 10 ^ 12; 365682722812 # 10 ^ 12; 169143213293 # 10 ^ 12];
  [-325325669158 # 10 ^ 12; 189706021964 # 10 ^ 12; 877265322780 # 10 ^ 13];
  [-240476254170 # 10 ^ 13; -287659532608 # 10 ^ 12; -117219543175 # 10 ^ 12];
  [-176860753121 # 10 ^ 12; -216393453025 # 10 ^ 12; -148647893090 # 10 ^ 13]] []) 0.

Definition a j := nth j [6; 10; 21; 33; 40] 1.
Definition b j := nth j [19#4; 9; 19; 30; 38] 1.
(* the pairs j < k, and the position of a pair in this list *)
Definition pairs := flat_map (fun k => map (fun j => (j, k)) (seq 0 k)) (seq 0 5).
Definition index j k := let l := Nat.min j k in let m := Nat.max j k in (m * (m - 1) / 2 + l)%nat.
Definition s j k := nth (index j k) [4; 14; 10; 33; 36; 42; 36; 37; 35; 31] 1.

Local Open Scope poly_scope.
Definition c (q : Q) : PolyExpr Qr := QrConst (Qred q).
Definition X i j : PolyExpr Qr := PVar (3 * j + i).
Definition V i j : PolyExpr Qr := PVar (15 + 3 * j + i).
Definition U j : PolyExpr Qr := PVar (30 + j).
Definition W j k : PolyExpr Qr := PVar (35 + index j k).
Definition sum (l : list (PolyExpr Qr)) := match l with [] => c 0 | p :: l => fold_left (fun p q => p + q) l p end.
Definition sum3 f := sum (map f (seq 0 3)).
Definition coords (f : nat -> nat -> PolyExpr Qr) := flat_map (fun j => map (fun i => f i j) (seq 0 3)) (seq 0 5).

Definition acceleration i j := let q := (7 * k2 / a j)%Q in
  c (- (7 * k2 * (m0 + mass j) / b j ^ 3)) * (X i j * U j ^ 3) +
  sum (flat_map (fun k => if Nat.eqb k j then [] else
    [c (q * mass k * a k / s j k ^ 3) * (X i k * W j k ^ 3);
     c (- (q * mass k * a j / s j k ^ 3)) * (X i j * W j k ^ 3);
     c (- (q * mass k * a k / b k ^ 3)) * (X i k * U k ^ 3)]) (seq 0 5)).
Definition rhs :=
  coords (fun i j => c (1#7) * V i j) ++ coords acceleration ++
  map (fun j => c (- (a j ^ 2 / (7 * b j ^ 2))) * (U j ^ 3 * sum3 (fun i => X i j * V i j))) (seq 0 5) ++
  map (fun '(j, k) => c (- (1 / (7 * s j k ^ 2))) * (W j k ^ 3 *
    sum3 (fun i => (c (a k) * X i k - c (a j) * X i j) * (c (a k) * V i k - c (a j) * V i j)))) pairs.

(* 1 / the length of a vector, rounded to 60 digits *)
Definition inv_length (f : nat -> Q) : Q :=
  Z.sqrt (Qfloor (10 ^ 120 / (f 0%nat ^ 2 + f 1%nat ^ 2 + f 2%nat ^ 2))) # 10 ^ 60.
Definition y0 : list Q :=
  flat_map (fun j => map (fun i => x0 i j / a j)%Q (seq 0 3)) (seq 0 5) ++
  flat_map (fun j => map (fun i => 7 * v0 i j / a j)%Q (seq 0 3)) (seq 0 5) ++
  map (fun j => b j * inv_length (fun i => x0 i j))%Q (seq 0 5) ++
  map (fun '(j, k) => s j k * inv_length (fun i => x0 i k - x0 i j))%Q pairs.
End Planets.
Definition c5_ivp : APIVP (C := Qr) (d := 45) :=
  {| ivp_rhs := exist _ Planets.rhs eq_refl; ivp_y0 := exist _ (map (fun q => toQr (Qred q)) Planets.y0) eq_refl |}.

(* B5: a rigid body without external forces *)
Definition b5_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy * vz; - (vx * vz); (-51#100)%Q * vx * vy); ivp_y0 := t(0%Q; 1%Q; 1%Q) |}.

(* E4: a falling body, y'' = 4/125 - 2/5 y'^2 *)
Definition e4_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; (4#125)%Q - (2#5)%Q * vy * vy); ivp_y0 := t(30%Q; 0%Q) |}.

(* QUAD: a quadrotor with a controller that lifts it to height 1.  The variables are the position,
   the velocity, the angles phi and theta, the angular rates, the sines and cosines of phi, theta
   and psi, and 1 / cos theta.  The arguments are the initial angular rates. *)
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

(** * Blow-up *)

(* COOP: two populations that help each other *)
Definition coop_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vx * (vy - 1%Q); vy * (vx - 1%Q)); ivp_y0 := t(1%Q; 2%Q) |}.

(* PAINLEVE: the first Painleve equation y'' = 6 y^2 + t *)
Definition painleve_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; 6%Q * vx * vx + vz; QrConst 1%Q); ivp_y0 := t(0%Q; 0%Q; 0%Q) |}.

(* WAVES: the amplitudes of three interacting waves *)
Definition waves_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy * vz; vx * vz; vx * vy); ivp_y0 := t(1%Q; 2%Q; 3%Q) |}.

(* COLLISION: a body that falls into the sun, x'' = - 1 / x^2, with u = 1 / x *)
Definition collision_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; - (vz * vz); - (vz * vz * vy)); ivp_y0 := t(1%Q; 0%Q; 1%Q) |}.

(* VDPBACK: the van der Pol oscillator for mu = 1 backwards in time *)
Definition vdpback_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(- vy; vx - (1%Q - vx * vx) * vy); ivp_y0 := t(2%Q; 2%Q) |}.

(* HEATBLOW: the heat equation with a quadratic source, u_t = u_xx + u^2, with 9 points *)
Definition heatblow_ivp : APIVP (C := Qr) :=
  let y1 := PVar 0 in let y2 := PVar 1 in let y3 := PVar 2 in
  let y4 := PVar 3 in let y5 := PVar 4 in let y6 := PVar 5 in
  let y7 := PVar 6 in let y8 := PVar 7 in let y9 := PVar 8 in
  {| ivp_rhs := t(     (-2)%Q * y1 + y1 * y1  + y2;
                  y1 + ((-2)%Q * y2 + y2 * y2) + y3;
                  y2 + ((-2)%Q * y3 + y3 * y3) + y4;
                  y3 + ((-2)%Q * y4 + y4 * y4) + y5;
                  y4 + ((-2)%Q * y5 + y5 * y5) + y6;
                  y5 + ((-2)%Q * y6 + y6 * y6) + y7;
                  y6 + ((-2)%Q * y7 + y7 * y7) + y8;
                  y7 + ((-2)%Q * y8 + y8 * y8) + y9;
                  y8 + ((-2)%Q * y9 + y9 * y9));
     ivp_y0 := t((9#25)%Q; (16#25)%Q; (21#25)%Q; (24#25)%Q; 1%Q;
                 (24#25)%Q; (21#25)%Q; (16#25)%Q; (9#25)%Q) |}.

(** * Constants *)

(* the constant is the first component at time 1.  Here y = 1 / (1 + t^2) and z = t / (1 + t^2)
   for PI and I^I, and y = 1 / (1 + t) for LN2 and SQRT2 *)
Definition pi_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(4%Q * vy; (-2)%Q * vy * vz; vy * vy - vz * vz); ivp_y0 := t(0%Q; 1%Q; 0%Q) |}.
Definition ipower_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t((-2)%Q * vx * vy; (-2)%Q * vy * vz; vy * vy - vz * vz); ivp_y0 := t(1%Q; 1%Q; 0%Q) |}.
Definition ln2_ivp : APIVP (C := Qr) := {| ivp_rhs := t(vy; - (vy * vy)); ivp_y0 := t(0%Q; 1%Q) |}.
Definition sqrt2_ivp : APIVP (C := Qr) := {| ivp_rhs := t((1#2)%Q * vx * vy; - (vy * vy)); ivp_y0 := t(1%Q; 1%Q) |}.

(* OMEGA: x e^x = t, with y = e^(-x) and z = 1 / (1 + x) *)
Definition omega_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy * vz; - (vy * vy * vz); - (vy * vz * vz * vz)); ivp_y0 := t(0%Q; 1%Q; 1%Q) |}.

(* CATALAN: the integral of (4 ln(1 + t) - ln(1 + t^2)) / (1 + t^2), with half of the numerator,
   z = 1 / (1 + t^2), u = t / (1 + t^2) and v = 1 / (1 + t) *)
Definition catalan_ivp : APIVP (C := Qr) :=
  let u := PVar 3 in let v := PVar 4 in
  {| ivp_rhs := t(2%Q * vy * vz; 2%Q * v - u; (-2)%Q * vz * u; vz * vz - u * u; - (v * v));
     ivp_y0 := t(0%Q; 0%Q; 1%Q; 0%Q; 1%Q) |}.

(** * Further equations *)

(* E1: Bessel's equation y'' = - (1 - u^2 / 4) y - u y', with u = 1 / (t + 1) *)
Definition e1_ivp : APIVP (C := Qr) :=
  {| ivp_rhs := t(vy; - ((1%Q - (1#4)%Q * vz * vz) * vx) - vz * vy; - (vz * vz));
     ivp_y0 := t((6713967071418030 # 10000000000000000)%Q; (9540051444747446 # 100000000000000000)%Q; 1%Q) |}.

(* E5: a pursuit curve, y'' = sqrt (1 + y'^2) / (25 - t), with the square root and 1 / (25 - t) *)
Definition e5_ivp : APIVP (C := Qr) := let u := PVar 3 in
  {| ivp_rhs := t(vy; vz * u; vy * u; u * u); ivp_y0 := t(0%Q; 0%Q; 1%Q; (1#25)%Q) |}.

(* B4: a curve on a torus, x' = - y - x z / r, y' = x - y z / r, z' = x / r for r = sqrt (x^2 + y^2),
   with u = 1 / r, where r' = - z *)
Definition b4_ivp : APIVP (C := Qr) := let u := PVar 3 in
  {| ivp_rhs := t(- vy - vx * vz * u; vx - vy * vz * u; vx * u; vz * u * u); ivp_y0 := t(3%Q; 0%Q; 0%Q; (1#3)%Q) |}.
