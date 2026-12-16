(* Formal solutions of polynomial IVPs over semirings other than the reals, computed with
   solution_coefficients (formalsolution.v).  The k-th entry is the derivative y^(k)(0),
   i.e. the k-th Hurwitz coefficient of the solution, computed exactly.

   1. Natural numbers (binary N): exponential generating functions of integer sequences.
   2. Integers (binary Z): systems with negative coefficients, e.g. the Lorenz system.
   3. Polynomials N[a]: a symbolic parameter; the coefficients are polynomials in a. *)
From Stdlib Require Import List NArith ZArith Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
Require Import algebra tuple polynomial liederiv formalsolution polyivp.
Open Scope algebra_scope.

#[global] Instance N_setoid : Setoid N.
Proof. exists (@eq N). split; auto. intros a b c -> ->; auto. Defined.
#[global] Instance N_rawRing : RawRing (A := N) :=
  {| zero := 0%N; one := 1%N; add := N.add; mul := N.mul |}.
#[global] Instance N_semiRing : SemiRing (A := N).
Proof. constructor; simpl; intros; try (intros ? ? -> ? ? ->; reflexivity); lia. Defined.

#[global] Instance Z_setoid : Setoid Z.
Proof. exists (@eq Z). split; auto. intros a b c -> ->; auto. Defined.
#[global] Instance Z_rawRing : RawRing (A := Z) :=
  {| zero := 0%Z; one := 1%Z; add := Z.add; mul := Z.mul |}.
#[global] Instance Z_semiRing : SemiRing (A := Z).
Proof. constructor; simpl; intros; try (intros ? ? -> ? ? ->; reflexivity); lia. Defined.

Section Problems.
Context {K : Type} `{SemiRing (A := K)} {d : nat}.
Definition x (i : nat) : @mpoly K d := poly_comp1 i.
Definition c (k : K) : @mpoly K d := const_to_mpoly d k.
(* y_i(0), y_i'(0), ..., y_i^(n)(0) *)
Definition coeffs (F : (@mpoly K d)^d) (y0 : K^d) (i n : nat) : list K :=
  solution_coefficients (lie_deriv F) (eval_at y0) (x i) n.
End Problems.

(** 1. Natural numbers *)
(* Increasing trees: for phi(y) = sum_k phi_k y^k, where phi_k is the number of shapes of a
   node with k children, T' = phi(T), T(0) = 0 is solved by the exponential generating
   function of the increasing trees; its n-th coefficient is the number of trees with n nodes. *)
Definition increasing_trees (phi : @mpoly N 1) (n : nat) : list N := coeffs t(phi) t(0%N) 0 n.
(* phi(y) = (1 + y)^2:  binary increasing trees, n! *)
Definition binary : @mpoly N 1 := (c 1 + x 0) * (c 1 + x 0).
(* phi(y) = 1 + y^2:  nodes with zero or two children, the tangent numbers (tan t) *)
Definition zero_two : @mpoly N 1 := c 1 + x 0 * x 0.
(* s' = s u, u' = 1 + u^2, (s, u)(0) = (1, 0):  s = sec t, secant numbers *)
Definition sec_F : (@mpoly N 2)^2 := t(x 0 * x 1; c 1 + x 1 * x 1).
(* y' = y z, z' = z, (y, z)(0) = (1, 1):  y = e^(e^t - 1), Bell numbers *)
Definition bell_F : (@mpoly N 2)^2 := t(x 0 * x 1; x 1).

Example binary_trees : increasing_trees binary 7 = [0; 1; 2; 6; 24; 120; 720; 5040]%N.
Proof. vm_compute. reflexivity. Qed.
Example tangent_numbers : increasing_trees zero_two 9 = [0; 1; 0; 2; 0; 16; 0; 272; 0; 7936]%N.
Proof. vm_compute. reflexivity. Qed.
Example sec_coeffs : coeffs sec_F t(1%N; 0%N) 0 10 = [1; 0; 1; 0; 5; 0; 61; 0; 1385; 0; 50521]%N.
Proof. vm_compute. reflexivity. Qed.
Example bell_coeffs : coeffs bell_F t(1%N; 1%N) 0 8 = [1; 1; 2; 5; 15; 52; 203; 877; 4140]%N.
Proof. vm_compute. reflexivity. Qed.

(** 2. Integers *)
(* y' = 1 - y^2, y(0) = 0:  tanh t *)
Definition tanh_F : (@mpoly Z 1)^1 := t(c 1%Z + c (-1)%Z * x 0 * x 0).
(* Lorenz with sigma = 10, rho = 28, beta = 3:
   x' = 10 (y - x), y' = x (28 - z) - y, z' = x y - 3 z *)
Definition lorenz_F : (@mpoly Z 3)^3 :=
  t(c 10%Z * x 1 + c (-10)%Z * x 0;
    c 28%Z * x 0 + c (-1)%Z * x 0 * x 2 + c (-1)%Z * x 1;
    x 0 * x 1 + c (-3)%Z * x 2).

Example tanh_coeffs : coeffs tanh_F t(0%Z) 0 7 = [0; 1; 0; -2; 0; 16; 0; -272]%Z.
Proof. vm_compute. reflexivity. Qed.

(** 3. A symbolic parameter: coefficients in N[a] *)
Definition a : @mpoly N 1 := poly_comp1 0.
(* y' = y^2, y(0) = a:  y^(n)(0) = n! a^(n+1) *)
Definition fact_a_F : (@mpoly (@mpoly N 1) 1)^1 := t(x 0 * x 0).
(* y' = a y z, z' = z, (y, z)(0) = (1, 1):  y = e^(a (e^t - 1)), the Touchard polynomials
   sum_k S(n,k) a^k with the Stirling numbers of the second kind *)
Definition touchard_F : (@mpoly (@mpoly N 1) 2)^2 := t(c a * x 0 * x 1; x 1).

Example fact_a_coeffs : coeffs fact_a_F t(a) 0 3 = [[0;1]; [0;0;1]; [0;0;0;2]; [0;0;0;0;6]]%N.
Proof. vm_compute. reflexivity. Qed.
Example touchard_coeffs : coeffs touchard_F t(1 : @mpoly N 1; 1) 0 4
  = [[1]; [0;1]; [0;1;1]; [0;1;3;1]; [0;1;7;6;1]]%N.
Proof. vm_compute. reflexivity. Qed.

(** Timings: order n, then the number of bits of the largest coefficient computed. *)
Definition bitsN (l : list N) := fold_right (fun v m => Nat.max (N.size_nat v) m) 0 l.
Definition bitsZ (l : list Z) := fold_right (fun v m => Nat.max (Z.to_nat (Z.log2 (Z.abs v) + 1)) m) 0 l.
Definition bitsP (l : list (@mpoly N 1)) := fold_right (fun p m => Nat.max (bitsN p) m) 0 l.

Time Eval vm_compute in bitsN (increasing_trees binary 100).
Time Eval vm_compute in bitsN (increasing_trees binary 200).

(* The first 100 tangent numbers (coefficients of tan up to order 199), checked against an
   independent computation: the Seidel-Entringer-Arnold (boustrophedon) triangle, whose
   n-th row ends with the zigzag number E_n; for odd n, E_n is a tangent number. *)
Fixpoint partial_sums (acc : N) (l : list N) : list N :=
  match l with nil => nil | v :: l' => (acc + v)%N :: partial_sums (acc + v)%N l' end.
Fixpoint zigzag_rows (n : nat) : list (list N) :=
  match n with
  | O => [[1%N]]
  | S m => let rows := zigzag_rows m in
           (0%N :: partial_sums 0 (rev (hd nil rows))) :: rows
  end.
Definition tan_reference (n : nat) : list N :=
  let E := rev (map (fun r => List.last r 0%N) (zigzag_rows n)) in
  map (fun k => if Nat.odd k then nth k E 0%N else 0%N) (seq 0 (S n)).
Fixpoint list_eqb (l l' : list N) : bool :=
  match l, l' with
  | nil, nil => true
  | v :: l, v' :: l' => N.eqb v v' && list_eqb l l'
  | _, _ => false
  end.

Example tan_reference_small : tan_reference 9 = [0; 1; 0; 2; 0; 16; 0; 272; 0; 7936]%N.
Proof. vm_compute. reflexivity. Qed.

Time Eval vm_compute in bitsN (tan_reference 199).
Time Eval vm_compute in list_eqb (increasing_trees zero_two 199) (tan_reference 199).
Time Eval vm_compute in bitsN (coeffs sec_F t(1%N; 0%N) 0 100).
Time Eval vm_compute in bitsN (coeffs bell_F t(1%N; 1%N) 0 100).
Time Eval vm_compute in bitsZ (coeffs tanh_F t(0%Z) 0 100).
Time Eval vm_compute in bitsZ (coeffs lorenz_F t(1%Z; 1%Z; 1%Z) 0 10).
Time Eval vm_compute in bitsZ (coeffs lorenz_F t(1%Z; 1%Z; 1%Z) 0 20).
Time Eval vm_compute in bitsZ (coeffs lorenz_F t(1%Z; 1%Z; 1%Z) 0 30).
Time Eval vm_compute in bitsP (coeffs touchard_F t(1 : @mpoly N 1; 1) 0 20).
Time Eval vm_compute in bitsP (coeffs touchard_F t(1 : @mpoly N 1; 1) 0 40).
