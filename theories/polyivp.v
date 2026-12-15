(* Polynomial initial value problems and the polynomials the solver computes from them:
   - polynomial expressions with rational coefficients (PolyExpr) and the problems
     y' = p(y), y(0) = y0 given by them (APIVP);
   - the iterated Lie derivatives L_f^n x_i, ..., x_i of the coordinates, the coefficients
     of the universal Taylor map (taylor_lists, from taylor_list in formalsolution.v);
   - the Taylor coefficients (D^k x_i)(y) / k! at a point y (taylor_coeffs, taylor_value);
   - the weighted l1 norm  sum_a |c_a| rho^|a|  of a polynomial (poly_norm_w).
   The definitions are generic over RawFieldOps, so that the solver computes them on balls;
   the lemmas below relate them to lie_deriv and to coefficients over the reals. *)
From Stdlib Require Import Psatz List ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean polynomial tuple combinatorics liederiv formalsolution.

Section Definitions.
Context `{RawFieldOps}.

Definition inject_nat_inv (n : nat) := inject_Q (QArith_base.Qmake 1 (Pos.of_nat n)).

Fixpoint inv_fact (n : nat) :=
  match n with
  | O => 1
  | S n' => inject_nat_inv n * inv_fact n'
  end.

(* for each coordinate x_i, the iterated Lie derivatives L_f^n x_i, ..., L_f x_i, x_i *)
Definition taylor_lists {d} (f : (@mpoly A (S d))^(S d)) n :=
  proj1_sig (seq_to_tuple (def := 0) (fun i => taylor_list (poly_lie_deriv f) (poly_comp1 i) n) (S d)).

(* the Taylor coefficients (D^k x_i)(y) / k!, from the derivative polynomials *)
Definition taylor_coeffs {d} (l : list (@mpoly A (S d))) (y : A^(S d)) : @poly A.
Proof.
  induction l.
  apply nil.
  apply (IHl ++ (cons (inv_fact (Datatypes.length IHl) * (eval_tuple a y)) nil)).
Defined.

Definition taylor_value {d} (l : list (@mpoly A (S d))) (y : A^(S d)) (t : A) : A :=
  eval_poly (taylor_coeffs l y) t.

(* the weighted l1 norm  sum_a |c_a| rho^|a| *)
Definition poly_norm_w {d} (rho : A) (p : A{x^d}) : A.
Proof.
  induction d.
  apply (abs p).
  induction p.
  apply 0.
  apply ((IHd a) + rho * IHp).
Defined.

Definition poly_vec_bound_w {d} {e} (rho : A) (p : A{x^S d}^e) : A.
Proof.
  induction e.
  apply 0.
  destruct (destruct_tuple_cons p) as [p0 [tl P]].
  apply (max (poly_norm_w rho p0) (IHe tl)).
Defined.

(* max(rho, weighted norm of p shifted to y) *)
Definition poly_M {d} (rho : A) (p : @mpoly A (S d) ^ (S d)) (y : A^(S d)) :=
  max rho (poly_vec_bound_w rho (shift_mpoly p y)).

Lemma poly_vec_bound_w_cons {d e} rho p0 (pt : (A{x^S d})^e) :
  poly_vec_bound_w (e := S e) rho (tuple_cons p0 pt) = max (poly_norm_w rho p0) (poly_vec_bound_w rho pt).
Proof.
Opaque poly_norm_w. simpl.
  destruct (destruct_tuple_cons (tuple_cons p0 pt)) as [p0' [pt' P]] eqn:E. setoid_rewrite E. clear E.
  apply tuple_cons_ext in P. destruct P as [-> ->]. reflexivity.
Qed.
Transparent poly_norm_w.

Lemma taylor_coeffs_length {d} (l : list (@mpoly A (S d))) y : length (taylor_coeffs l y) = length l.
Proof. induction l; [reflexivity|]. simpl. rewrite length_app, IHl. simpl. apply PeanoNat.Nat.add_1_r. Qed.
End Definitions.

(* polynomial expressions with rational coefficients *)
Declare Scope poly_scope.
Delimit Scope poly_scope with poly.
Inductive PolyExpr : Type :=
| PConst : QArith_base.Q -> PolyExpr
| PVar : nat -> PolyExpr
| PAdd : PolyExpr -> PolyExpr -> PolyExpr
| PSub : PolyExpr -> PolyExpr -> PolyExpr
| POpp : PolyExpr -> PolyExpr
| PMul : PolyExpr -> PolyExpr -> PolyExpr
| PPow : PolyExpr -> nat -> PolyExpr.

Notation "x + y" := (PAdd x y) : poly_scope.
Notation "- x" := (POpp x) : poly_scope.
Notation "x - y" := (PSub x y) : poly_scope.
Notation "x * y" := (PMul x y) : poly_scope.
Notation "x ^ n" := (PPow x n) (at level 30, right associativity) : poly_scope.
Coercion PConst : QArith_base.Q >-> PolyExpr.
Notation "'vx'" := (PVar 0) (only parsing) : poly_scope.
Notation "'vy'" := (PVar 1) (only parsing) : poly_scope.
Notation "'vz'" := (PVar 2) (only parsing) : poly_scope.

(* the problem y' = rhs(y), y(0) = y0 *)
Record APIVP {d} := {
  ivp_rhs : PolyExpr^d;
  ivp_y0 : QArith_base.Q^d
}.

Section MakeIVP.
Context `{RawFieldOps}.
Definition make_poly d (p : PolyExpr) : (@mpoly A d).
Proof.
  induction p.
  - apply (const_to_mpoly d (inject_Q q)).
  - apply (poly_comp1 n).
  - apply (IHp1 + IHp2).
  - apply (IHp1 + const_to_mpoly d (opp 1) * IHp2).
  - apply (const_to_mpoly d (opp 1) * IHp).
  - apply (IHp1 * IHp2).
  - apply (npow IHp n).
Defined.
Definition vecp {e} d (p : PolyExpr^e) : (@mpoly A d)^e := tuple_map (make_poly d) p.
End MakeIVP.

Section Reals.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing : (ComRingTheory (A := A)).
Local Open Scope algebra_scope.

Lemma inv_fact_inv_factorial (n : nat) : inv_fact n == (![n] : A).
Proof.
  induction n; [reflexivity|]. simpl. rewrite IHn. unfold inject_nat_inv.
  rewrite Pos.of_nat_succ. apply ring_eq_mult_eq; reflexivity.
Qed.

Lemma taylor_coeffs_nth {d} (l : list (@mpoly A (S d))) y k :
  (k < length l)%nat -> nth k (taylor_coeffs l y) 0 == inv_fact k * (nth k (rev l) 0).[y].
Proof.
  intros Hk. induction l; [inversion Hk|].
  assert (C : taylor_coeffs (a :: l) y = taylor_coeffs l y ++ [inv_fact (length (taylor_coeffs l y)) * a.[y]])
    by reflexivity.
  rewrite C. simpl rev.
  destruct (PeanoNat.Nat.lt_ge_cases k (length l)) as [Hlt|Hge].
  - rewrite app_nth1 by (rewrite taylor_coeffs_length; auto).
    rewrite app_nth1 by (rewrite length_rev; auto). auto.
  - assert (E : k = length l) by (apply PeanoNat.Nat.le_antisymm; [apply le_S_n; exact Hk|exact Hge]).
    subst k. rewrite <-(taylor_coeffs_length l y) at 1. rewrite nth_middle, taylor_coeffs_length.
    rewrite <-length_rev, nth_middle, length_rev. reflexivity.
Qed.

End Reals.
