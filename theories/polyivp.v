(* Polynomial initial value problems and the polynomials the solver computes from them:
   - polynomial expressions with rational coefficients (PolyExpr) and the problems
     y' = p(y), y(0) = y0 given by them (APIVP);
   - the derivative polynomials D^n x_i, ..., D x_i, x_i along y' = f(y) (deriv_list);
   - the Taylor coefficients (D^k x_i)(y) / k! at a point y (taylor_coeffs, taylor_value);
   - the weighted l1 norm  sum_a |c_a| rho^|a|  of a polynomial (poly_norm_w).
   The definitions are generic over RawFieldOps, so that the solver computes them on balls;
   the lemmas below relate them to time_deriv and to coefficients over the reals. *)
From Stdlib Require Import Psatz List ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean polynomial tuple combinatorics timederiv.

Section Definitions.
Context `{RawFieldOps}.

Definition inject_nat_inv (n : nat) := inject_Q (QArith_base.Qmake 1 (Pos.of_nat n)).

Fixpoint inv_fact (n : nat) :=
  match n with
  | O => 1
  | S n' => inject_nat_inv n * inv_fact n'
  end.

(* the coefficient of x^k *)
Definition poly_coeff {d} (p : A{x^d}) (k : nat^d) : A.
Proof.
  induction d.
  apply p.
  destruct (destruct_tuple_cons k) as [hd [tl P]].
  apply (IHd (nth hd p 0) tl).
Defined.

(* the derivative polynomials D^n x_i, ..., D x_i, x_i along y' = f(y), highest order first *)
Definition deriv_list {d} (f : (@mpoly A (S d))^(S d)) (n i : nat) : list (@mpoly A (S d)).
Proof.
  induction n.
  apply (cons (poly_comp1 i) nil).
  apply (cons (sum (fun j => (tuple_nth j f 0) * (poly_pdiff j (hd 0 IHn))) (S d)) IHn).
Defined.

Definition deriv_lists {d} (f : (@mpoly A (S d))^(S d)) n :=
  proj1_sig (seq_to_tuple (def := 0) (deriv_list (d := d) f n) (S d)).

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

Lemma poly_vec_bound_w_cons_eq {d e} rho p0 (pt : (A{x^S d})^e) :
  poly_vec_bound_w (e := S e) rho (tuple_cons p0 pt) = max (poly_norm_w rho p0) (poly_vec_bound_w rho pt).
Proof.
Opaque poly_norm_w. simpl.
  destruct (destruct_tuple_cons (tuple_cons p0 pt)) as [p0' [pt' P]] eqn:E. setoid_rewrite E. clear E.
  apply tuple_cons_ext in P. destruct P as [-> ->]. reflexivity.
Qed.
Transparent poly_norm_w.

Lemma poly_coeff_cons {d} (p : A{x^(S d)}) hd tl : poly_coeff p (tuple_cons hd tl) = poly_coeff (nth hd p 0) tl.
Proof.
  simpl. destruct (destruct_tuple_cons (tuple_cons hd tl)) as [hd' [tl' P]].
  apply tuple_cons_ext in P. destruct P as [-> ->]. reflexivity.
Qed.

Lemma deriv_list_length {d} (f : (@mpoly A (S d))^(S d)) n i : length (deriv_list f n i) = S n.
Proof. induction n; simpl; auto. Qed.

Lemma deriv_list_skipn {d} (f : (@mpoly A (S d))^(S d)) n N i : (N <= n)%nat ->
  skipn (n - N)%nat (deriv_list f n i) = deriv_list f N i.
Proof.
  intros L. replace n with (N + (n - N))%nat at 2 by lia. induction (n - N)%nat as [|k IH]; [simpl; f_equal; lia|].
  replace (N + S k)%nat with (S (N + k)) by lia. simpl. auto.
Qed.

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
Notation "'v1'" := (PVar 3) : poly_scope.
Notation "'v2'" := (PVar 4) : poly_scope.
Notation "'v3'" := (PVar 5) : poly_scope.
Notation "'v4'" := (PVar 6) : poly_scope.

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

(* iterated partial derivatives Dx[k] (algebra.v) *)
#[global] Instance derive_helper_proper_full `{PartialDifferentialRing} {d} i :
  Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (derive_rec_helper (d := d) i).
Proof.
  intros a b eq k1 k2 eq'. revert i. induction d; intros; simpl; [rewrite eq; reflexivity|].
  destruct (destruct_tuple_cons k1) as [hd [tl ->]]. destruct (destruct_tuple_cons k2) as [hd' [tl' ->]].
  apply tuple_cons_equiv in eq'. destruct eq'.
  enough (hd = hd') as -> by (apply nth_derivative_proper; setoid_rewrite IHd; try reflexivity; auto).
  simpl in H1; auto.
Defined.

#[global] Instance derive_rec_proper_full `{PartialDifferentialRing} {d} :
  Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (derive_rec (d := d)).
Proof. unfold derive_rec. apply derive_helper_proper_full. Defined.

Lemma deriv_rec_next_pdiff `{PartialDifferentialRing} {m} f (k : nat^m) i : (i < m)%nat ->
  derive_rec (pdiff i f) k == derive_rec f (k + nth1 m i).
Proof.
  intros. unfold derive_rec. rewrite deriv_next_helper.
  enough (forall j, D[i + j] (derive_rec_helper j f k) == derive_rec_helper j f (k + nth1 m i)).
  { replace i with (i + 0)%nat at 1 by lia. apply H2. }
  generalize dependent i; induction m; intros; try lia.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  destruct i.
  - replace (0 + j)%nat with j by lia. simpl nth1. setoid_rewrite tuple_cons_plus.
    replace (k0 + 1)%nat with (S k0) by lia. rewrite add0, !derive_rec_helper_next.
    rewrite nth_derivative_S, nth_deriv_independent. reflexivity.
  - simpl nth1. setoid_rewrite tuple_cons_plus. replace (k0 + 0)%nat with k0 by lia.
    rewrite !derive_rec_helper_next, <-nth_deriv_independent. apply nth_derivative_proper.
    replace (S i + j)%nat with (i + S j)%nat by lia. apply IHm; lia.
Qed.

Section Reals.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing : (ComRingTheory (A := A)).
Local Open Scope algebra_scope.

Lemma two_nonneg : 0 <= (#2 : A).
Proof. rewrite ntimes_embed; apply ntimes_nonneg, le_0_1. Qed.

Lemma inv_fact_inv_factorial (n : nat) : inv_fact n == (![n] : A).
Proof.
  induction n; [reflexivity|]. simpl. rewrite IHn. unfold inject_nat_inv.
  rewrite Pos.of_nat_succ. apply ring_eq_mult_eq; reflexivity.
Qed.

Lemma eval_poly_sum (p : @poly A) (x : A) : eval_poly p x == sum (fun i => (nth i p 0) * npow x i) (length p).
Proof.
  induction p; [reflexivity|].
  simpl. rewrite sum_S_fun, IHp.
  apply ring_eq_plus_eq; [simpl; ring|].
  rewrite sum_mult. apply sum_ext. intros. simpl. ring.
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

(* the list holds the iterates of the time derivative *)
Lemma deriv_list_nth {d} (f : (@mpoly A (S d))^(S d)) n i n0 : (n0 < S n)%nat ->
  nth (n - n0) (deriv_list f n i) 0 == Nat.iter n0 (time_deriv f) (poly_comp1 i).
Proof.
  revert n0. induction n; intros n0 Hn0.
  - replace n0 with 0%nat by lia. reflexivity.
  - destruct (PeanoNat.Nat.lt_ge_cases n0 (S n)) as [L|L].
    + replace (S n - n0)%nat with (S (n - n0))%nat by lia. apply IHn; auto.
    + replace n0 with (S n) by lia. replace (S n - S n)%nat with 0%nat by lia.
      simpl nth. simpl Nat.iter. unfold time_deriv. apply sum_ext. intros j Hj.
      apply mult_poly_proper; [reflexivity|].
      replace (hd [] (deriv_list f n i)) with (nth 0 (deriv_list f n i) 0) by (destruct (deriv_list f n i); reflexivity).
      apply (mpoly_pdiff_proper (S d) j).
      replace 0%nat with (n - n)%nat by lia. apply IHn. lia.
Qed.

Lemma poly_vec_bound_w_cons {d e} rho p0 pt :
  poly_vec_bound_w (A := A) (d := d) (e := S e) rho (tuple_cons p0 pt) == max (poly_norm_w rho p0) (poly_vec_bound_w rho pt).
Proof. rewrite poly_vec_bound_w_cons_eq. reflexivity. Qed.

Lemma poly_coeff0 {d} k : poly_coeff (0 : A{x^d}) k == 0.
Proof.
  induction d; [reflexivity|].
  destruct (destruct_tuple_cons k) as [hd [tl ->]].
  rewrite poly_coeff_cons. destruct hd; apply IHd.
Qed.

Lemma deriv_rec_0 {d e} (k : nat^e) : Dx[k] (0 : A{x^d}) == 0.
Proof.
  enough (forall i, derive_rec_helper i (0 : A{x^d}) k == (0 : A{x^d})) by (unfold derive_rec; apply H).
  induction e; intros; [reflexivity|].
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  rewrite derive_rec_helper_next, nth_derivative_proper by apply IHe.
  induction k0; [reflexivity|]. rewrite nth_derivative_S. simpl. rewrite poly_pdiff0. apply IHk0.
Qed.

Lemma deriv_rec_ntimes {d} (p : A{x^d}) (k : nat^d) n : Dx[k] (ntimes n p) == ntimes n (Dx[k] p).
Proof. induction n; [apply deriv_rec_0|]. simpl ntimes. rewrite derive_rec_plus, IHn. reflexivity. Qed.

Lemma ntimes_eval {d} (p : A{x^d}) n x : (ntimes n p).[x] == ntimes n (p.[x]).
Proof. induction n; simpl; [rewrite zero_poly_eval; reflexivity|]. rewrite mpoly_add_spec, IHn. reflexivity. Qed.

Lemma nth_derivative_0 {d} (p : A{x^d}) i : nth_derivative i p 0 == p.
Proof. reflexivity. Qed.

Lemma poly_eval_0 {d} (p : A{x^S d}) : p.{0} == nth 0 p 0.
Proof.
  destruct p; simpl; [setoid_rewrite nil_eval; reflexivity|].
  unfold eval_mpoly. simpl. rewrite const_to_mpoly_zero, mulC, mul0, add0. reflexivity.
Qed.

Lemma pdiff_nth0 {d} (p : A{x^S d}) i : D[i] (nth 0 p 0) == nth 0 (D[S i] p) 0.
Proof. destruct p; simpl; [setoid_rewrite poly_pdiff0|]; reflexivity. Qed.

Lemma nth_derivative_nth0 {d} (p : A{x^S d}) i k : nth_derivative i (nth 0 p 0) k == nth 0 (nth_derivative (S i) p k) 0.
Proof.
  induction k; [reflexivity|].
  rewrite nth_derivative_S, nth_deriv_independent, IHk, pdiff_nth0.
  apply nth_proper_list. rewrite nth_derivative_S, nth_deriv_independent. reflexivity.
Qed.

Lemma derive_rec_helper_nth0 {d e} (p : A{x^S d}) (k : nat^e) i :
  derive_rec_helper i (nth 0 p 0) k == nth 0 (derive_rec_helper (S i) p k) 0.
Proof.
  revert i. induction e; intros; [reflexivity|].
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  rewrite !derive_rec_helper_next, nth_derivative_proper by apply IHe.
  apply nth_derivative_nth0.
Qed.

Lemma nth_derivative_poly_spec (p : A{x^1}) k : nth 0 (nth_derivative 0 p k) 0 == [k]! * (nth k p 0).
Proof.
  revert p. induction k; intros; [simpl; ring|].
  rewrite nth_proper_list by apply nth_derivative_S.
  rewrite IHk. simpl (D[_]_). rewrite derive_poly_nth, ntimes_spec, <-mulA.
  apply ring_eq_mult_eq; [|reflexivity]. simpl. rewrite mulC. reflexivity.
Qed.

(* the coefficient of x^k is (Dx[k] p)(0) / k! *)
Lemma poly_coeff_deriv {d} (p : A{x^S d}) k : poly_coeff p k == t![k] * (Dx[k] p).[0].
Proof.
  revert p k. induction d; intros p k.
  - simpl. destruct (destruct_tuple_cons k) as [k0 [kt ->]].
    unfold derive_rec. simpl.
    destruct (destruct_tuple_cons (tuple_cons k0 kt)) as [k0' [kt' P]].
    destruct (tuple_cons_ext _ _ _ _ P) as [<- <-].
    rewrite poly_eval_0, nth_derivative_poly_spec.
    rewrite mul1, <-mulA, (mulC ![k0]), fact_invfact, mulC, mul1. reflexivity.
  - destruct (destruct_tuple_cons k) as [k0 [kt ->]].
    rewrite poly_coeff_cons, IHd.
    enough ((Dx[tuple_cons k0 kt] p).[0] == [k0]! * ((Dx[kt] ((nth k0 p 0) : A{x^(S d)}))).[0]) as ->.
    { rewrite <-mulA. apply ring_eq_mult_eq; [|reflexivity].
      rewrite inv_factt_cons, mulC, <-mulA, fact_invfact. ring. }
    clear IHd. revert p. induction k0; intros.
    + unfold derive_rec. rewrite derive_rec_helper_next. simpl factorial. ring_simplify.
      rewrite nth_derivative_0, vec0_cons, eval_tuple_cons_simpl, poly_eval_0, derive_rec_helper_nth0.
      reflexivity.
    + rewrite <-deriv_rec_next, IHk0.
      setoid_rewrite derive_poly_nth.
      rewrite deriv_rec_ntimes, ntimes_eval, ntimes_spec, <-mulA.
      apply ring_eq_mult_eq; [|reflexivity]. simpl. ring.
Qed.
End Reals.
