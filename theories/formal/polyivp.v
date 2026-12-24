(* Polynomial initial value problems and the polynomials the solver computes from them:
   - the polynomial IVP as an instance of formal solutions (polynomial_ode_formal_solution);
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
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics formalsolution polynomial.
Import ListNotations.

(* the Lie derivative of polynomials with only the raw operations, so that the solver can
   compute it on balls; over a semiring it is lie_deriv (poly_lie_deriv_eq) *)
Section RawPolynomialLieDerivative.
Context {K : Type} `{K_rawRing : RawRing (A := K)}.
Context {d : nat}.

Definition poly_lie_deriv (F : (@mpoly K d)^d) (p : @mpoly K d) : @mpoly K d :=
  sum (fun j => tuple_nth j F 0 * poly_pdiff j p) d.
End RawPolynomialLieDerivative.

Section PolynomialLieDerivative.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.

Lemma poly_lie_deriv_eq (F : (@mpoly K d)^d) : poly_lie_deriv F = lie_deriv F.
Proof. reflexivity. Qed.

#[global] Instance poly_lie_deriv_derivation (F : (@mpoly K d)^d) : Derivation (lie_deriv F).
Proof. apply lie_deriv_derivation. Qed.
End PolynomialLieDerivative.

(* The polynomial instance:  y' = F(y), y(0) = y0  with F a polynomial vector field. *)
Section PolynomialODE.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.
Abbreviation P := (@mpoly K d).

(* evaluation at the initial value y0 *)
Definition eval_at (y0 : K^d) (p : P) : K := p.[y0].

#[global] Instance eval_at_hom (y0 : K^d) : SemiRingHom (eval_at y0).
Proof.
  unfold eval_at; constructor.
  - apply pmeval_proper.
  - rewrite zero_poly_eval; reflexivity.
  - rewrite <- (const_to_mpoly_eval d 1 y0); apply pmeval_proper.
    symmetry; apply const_to_mpoly_one.
  - intros; apply mpoly_add_spec.
  - intros; apply mpoly_mul_spec.
Qed.

(* the formal solution of the polynomial IVP exists and is unique *)
Theorem polynomial_ode_formal_solution (F : P^d) (y0 : K^d) :
  formal_solution (lie_deriv F) (eval_at y0) (taylor_map (lie_deriv F) (eval_at y0))
  /\ forall phi, formal_solution (lie_deriv F) (eval_at y0) phi ->
           forall p, phi p == taylor_map (lie_deriv F) (eval_at y0) p.
Proof.
  split; [apply taylor_map_formal_solution | apply formal_solution_unique].
  all: typeclasses eauto.
Qed.

(* the i-th component y_i = tau(x_i) of the formal solution satisfies
   y_i' = tau(F_i) and y_i(0) = y0_i *)
Theorem polynomial_solution_component (F : P^d) (y0 : K^d) i : (i < d)%nat ->
  pdiff 0 (taylor_map (lie_deriv F) (eval_at y0) (poly_comp1 i))
    == taylor_map (lie_deriv F) (eval_at y0) (F\_i)
  /\ hhead (taylor_map (lie_deriv F) (eval_at y0) (poly_comp1 i)) == y0\_i.
Proof.
  intros Hi. destruct (proj1 (polynomial_ode_formal_solution F y0)) as [Hhom Hd Hh]. split.
  - rewrite <- Hd. rewrite (lie_deriv_variable F (poly_comp1 i) i Hi); [reflexivity|..].
    + apply poly_comp_diff1; exact Hi.
    + intros j _ N; apply poly_comp_diff0; exact N.
  - rewrite Hh. unfold eval_at. apply poly_comp1_eval.
Qed.
End PolynomialODE.

Section TaylorGeneric.
Context `{A_rawRing : RawRing}.

(* multiply the k-th entry by sc (k0 + k) *)
Fixpoint scale_coeffs (sc : nat -> A -> A) (k0 : nat) (l : list A) : list A :=
  match l with
  | nil => nil
  | c :: l' => sc k0 c :: scale_coeffs sc (S k0) l'
  end.

Lemma scale_coeffs_length sc k0 l : length (scale_coeffs sc k0 l) = length l.
Proof. revert k0; induction l; intros; simpl; auto. Qed.

Lemma scale_coeffs_nth sc k0 l k : (k < length l)%nat -> nth k (scale_coeffs sc k0 l) 0 = sc (k0 + k)%nat (nth k l 0).
Proof.
  revert k0 k; induction l as [|c l IH]; intros k0 k Hk; [simpl in Hk; lia|].
  destruct k; simpl; [rewrite PeanoNat.Nat.add_0_r; reflexivity|].
  rewrite IH by (simpl in Hk; lia). f_equal. lia.
Qed.

(* the Taylor coefficients sc k (q_k(y)) of a list q_n, ..., q_0 of polynomials *)
Definition taylor_coeffs_with (sc : nat -> A -> A) {d} (l : list (@mpoly A (S d))) (y : A^(S d)) : @poly A :=
  scale_coeffs sc 0 (rev' (map (fun q => eval_tuple q y) l)).

(* their Horner evaluation at t, where t acts on the coefficients by act *)
Definition taylor_value_with {K : Type} (act : K -> A -> A) (sc : nat -> A -> A) {d}
  (l : list (@mpoly A (S d))) (y : A^(S d)) (t : K) : A :=
  eval_poly_act act (taylor_coeffs_with sc l y) t.

Lemma taylor_coeffs_with_length sc {d} (l : list (@mpoly A (S d))) y : length (taylor_coeffs_with sc l y) = length l.
Proof. unfold taylor_coeffs_with, rev'. rewrite <- rev_alt, scale_coeffs_length, length_rev, length_map. reflexivity. Qed.

Lemma taylor_coeffs_with_nth sc {d} (l : list (@mpoly A (S d))) y k :
  (k < length l)%nat -> nth k (taylor_coeffs_with sc l y) 0 = sc k ((nth k (rev l) 0).[y]).
Proof.
  intros Hk. unfold taylor_coeffs_with, rev'. rewrite <- rev_alt.
  rewrite scale_coeffs_nth by (rewrite length_rev, length_map; exact Hk).
  rewrite <- map_rev, (nth_indep _ _ ((fun q => eval_tuple q y) 0)) by (rewrite length_map, length_rev; exact Hk).
  rewrite (map_nth (fun q => eval_tuple q y)). reflexivity.
Qed.
End TaylorGeneric.

(* coefficientwise map of multivariate polynomials *)
Fixpoint mpoly_map {X Y} (g : X -> Y) {n} : @mpoly X n -> @mpoly Y n :=
  match n return @mpoly X n -> @mpoly Y n with
  | O => g
  | S n => map (mpoly_map g)
  end.

(* the list q_n, ..., q_0 with sc k applied to the coefficients of q_k *)
Fixpoint scale_list {X Y} (sc : nat -> X -> Y) {n} (l : list (@mpoly X n)) : list (@mpoly Y n) :=
  match l with
  | nil => nil
  | p :: l' => mpoly_map (sc (length l')) p :: scale_list sc l'
  end.

Lemma scale_list_length {X Y} (sc : nat -> X -> Y) {n} (l : list (@mpoly X n)) : length (scale_list sc l) = length l.
Proof. induction l; simpl; auto. Qed.

Lemma scale_list_skipn {X Y} (sc : nat -> X -> Y) {n} (l : list (@mpoly X n)) j : skipn j (scale_list sc l) = scale_list sc (skipn j l).
Proof. revert l. induction j as [|j IH]; intros [|p l]; cbn [skipn scale_list]; auto. Qed.

(* scaling the coefficients of the polynomials scales the Taylor coefficients *)
Section ScaleList.
Context `{A_semiRing : SemiRing}.
Variable sc : nat -> A -> A.
Hypothesis sc_proper : forall k a b, a == b -> sc k a == sc k b.
Hypothesis sc_0 : forall k, sc k 0 == 0.
Hypothesis sc_add : forall k a b, sc k (a + b) == sc k a + sc k b.
Hypothesis sc_mul : forall k a b, sc k (a * b) == a * sc k b.

Lemma eval_mpoly_map k n (p : @mpoly A n) (y : A^n) : (mpoly_map (sc k) p).[y] == sc k (p.[y]).
Proof.
  revert p y. induction n as [|n IH]; intros p y; [reflexivity|].
  destruct (destruct_tuple_cons y) as [hd [tl ->]].
  induction p as [|p0 p IHp]; cbn [mpoly_map map].
  - change (@nil (@mpoly A n)) with (0 : @mpoly A (S n)). rewrite !zero_poly_eval, sc_0. reflexivity.
  - rewrite (sc_proper _ _ _ (eval_tuple_cons p0 p hd tl)), sc_add, sc_mul, <- IH, <- IHp. apply eval_tuple_cons.
Qed.

Lemma scale_coeffs_snoc k0 l a : scale_coeffs sc k0 (l ++ [a]) = scale_coeffs sc k0 l ++ [sc (k0 + length l)%nat a].
Proof.
  revert k0. induction l as [|b l IH]; intros k0; cbn [app scale_coeffs length].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.

Lemma scale_coeffs_id k0 (l : list A) : scale_coeffs (fun _ c => c) k0 l = l.
Proof. revert k0. induction l as [|b l IH]; intros k0; cbn [scale_coeffs]; rewrite ?IH; reflexivity. Qed.

Lemma taylor_coeffs_scale_list {d} (l : list (@mpoly A (S d))) y :
  Forall2 SetoidClass.equiv (taylor_coeffs_with (fun _ c => c) (scale_list sc l) y) (taylor_coeffs_with sc l y).
Proof.
  unfold taylor_coeffs_with, rev'. rewrite <- !rev_alt, scale_coeffs_id.
  induction l as [|p l IH]; [constructor|]. cbn [scale_list map rev].
  rewrite scale_coeffs_snoc, length_rev, length_map. apply Forall2_app; [exact IH|].
  constructor; [apply eval_mpoly_map|constructor].
Qed.

Lemma taylor_value_scale_list {K} (act : K -> A -> A) {d} (l : list (@mpoly A (S d))) y t :
  (forall a b, a == b -> act t a == act t b) ->
  taylor_value_with act (fun _ c => c) (scale_list sc l) y t == taylor_value_with act sc l y t.
Proof.
  intros Ha. unfold taylor_value_with. induction (taylor_coeffs_scale_list l y) as [|a b p q E F IH]; cbn [eval_poly_act]; [reflexivity|].
  rewrite E, (Ha _ _ IH). reflexivity.
Qed.
End ScaleList.

(* the weighted l1 norm  sum_a nrm(c_a) rho^|a| of a polynomial with coefficients in X,
   for a norm bound nrm : X -> A; the weighted norm below is nrm = abs *)
Section NormGeneric.
Context `{RawFieldOps}.
Context {X : Type} `{X_rawRing : RawRing (A := X)}.
Variable nrm : X -> A.

Definition poly_norm_with {d} (rho : A) (p : @mpoly X d) : A.
Proof.
  induction d.
  apply (nrm p).
  induction p.
  apply 0.
  apply ((IHd a) + rho * IHp).
Defined.

Definition poly_vec_bound_with {d} {e} (rho : A) (p : (@mpoly X (S d))^e) : A.
Proof.
  induction e.
  apply 0.
  destruct (destruct_tuple_cons p) as [p0 [tl P]].
  apply (max (poly_norm_with rho p0) (IHe tl)).
Defined.

(* max(rho, weighted norm of p shifted to y) *)
Definition poly_M_with {d} (rho : A) (p : (@mpoly X (S d))^(S d)) (y : X^(S d)) :=
  max rho (poly_vec_bound_with rho (shift_mpoly p y)).

Lemma poly_vec_bound_with_cons {d e} rho p0 (pt : (@mpoly X (S d))^e) :
  poly_vec_bound_with (e := S e) rho (tuple_cons p0 pt) = max (poly_norm_with rho p0) (poly_vec_bound_with rho pt).
Proof.
Opaque poly_norm_with. simpl.
  destruct (destruct_tuple_cons (tuple_cons p0 pt)) as [p0' [pt' P]] eqn:E. setoid_rewrite E. clear E.
  apply tuple_cons_ext in P. destruct P as [-> ->]. reflexivity.
Qed.
Transparent poly_norm_with.
End NormGeneric.

Section Definitions.
Context `{RawFieldOps}.

Definition inject_nat_inv (n : nat) := inject_Q (QArith_base.Qmake 1 (Pos.of_nat n)).

Fixpoint inv_fact (n : nat) :=
  match n with
  | O => 1
  | S n' => inject_nat_inv n * inv_fact n'
  end.

(* k! *)
Fixpoint fact_pos (k : nat) : positive := match k with O => 1%positive | S k' => (Pos.of_nat k * fact_pos k')%positive end.

(* for each coordinate x_i, the iterated Lie derivatives L_f^n x_i, ..., L_f x_i, x_i *)
Definition taylor_lists {d} (f : (@mpoly A (S d))^(S d)) n :=
  proj1_sig (seq_to_tuple (def := 0) (fun i => taylor_list (poly_lie_deriv f) (poly_comp1 i) n) (S d)).

Lemma taylor_lists_nth {d} (f : (@mpoly A (S d))^(S d)) n i : (i < S d)%nat ->
  tuple_nth i (taylor_lists f n) nil = taylor_list (poly_lie_deriv f) (poly_comp1 i) n.
Proof.
  intros Hi. unfold taylor_lists. destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig].
  rewrite (tuple_nth_default _ _ _ 0) by exact Hi. apply T, Hi.
Qed.

(* the lists of order N from the lists F of order n, without computing those of F again *)
Definition taylor_lists_from {d} (f : (@mpoly A (S d))^(S d)) n (F : (list (@mpoly A (S d)))^(S d)) N :=
  proj1_sig (seq_to_tuple (def := nil) (fun i =>
    skipn (n - N) (taylor_extend (poly_lie_deriv f) (poly_comp1 i) (N - n) (tuple_nth i F nil))) (S d)).

Lemma taylor_lists_from_ok {d} (f : (@mpoly A (S d))^(S d)) n N : taylor_lists_from f n (taylor_lists f n) N = taylor_lists f N.
Proof.
  apply (tuple_nth_eq _ _ nil). intros i Hi. rewrite taylor_lists_nth by exact Hi.
  unfold taylor_lists_from. destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite T by exact Hi.
  rewrite taylor_lists_nth, taylor_extend_list by exact Hi.
  replace (n - N)%nat with (N - n + n - N)%nat by lia. apply taylor_list_skipn. lia.
Qed.

(* the Taylor coefficients q_k(y) / k! of a list q_n, ..., q_0 of polynomials; for
   l = taylor_list D p n this is solution_coefficients D (eval at y) p n divided by k! *)
Definition taylor_coeffs {d} (l : list (@mpoly A (S d))) (y : A^(S d)) : @poly A :=
  taylor_coeffs_with (fun k c => inv_fact k * c) l y.

(* the Taylor polynomial evaluated at t : A *)
Definition taylor_value {d} (l : list (@mpoly A (S d))) (y : A^(S d)) (t : A) : A :=
  taylor_value_with mul (fun k c => inv_fact k * c) l y t.

(* max(rho, weighted norm of p shifted to y) *)
Definition poly_M {d} (rho : A) (p : @mpoly A (S d) ^ (S d)) (y : A^(S d)) := poly_M_with abs rho p y.

End Definitions.

(* polynomial expressions with coefficients in C *)
Declare Scope poly_scope.
Delimit Scope poly_scope with poly.
Inductive PolyExpr {C : Type} : Type :=
| PConst : C -> PolyExpr
| PVar : nat -> PolyExpr
| PAdd : PolyExpr -> PolyExpr -> PolyExpr
| PSub : PolyExpr -> PolyExpr -> PolyExpr
| POpp : PolyExpr -> PolyExpr
| PMul : PolyExpr -> PolyExpr -> PolyExpr
| PPow : PolyExpr -> nat -> PolyExpr.
Arguments PolyExpr : clear implicits.

Notation "x + y" := (PAdd x y) : poly_scope.
Notation "- x" := (POpp x) : poly_scope.
Notation "x - y" := (PSub x y) : poly_scope.
Notation "x * y" := (PMul x y) : poly_scope.
Notation "x ^ n" := (PPow x n) (at level 30, right associativity) : poly_scope.
Notation "'vx'" := (PVar 0) (only parsing) : poly_scope.
Notation "'vy'" := (PVar 1) (only parsing) : poly_scope.
Notation "'vz'" := (PVar 2) (only parsing) : poly_scope.

(* the problem y' = rhs(y), y(0) = y0 with coefficients and initial value in C *)
Record APIVP {C : Type} {d : nat} := {
  ivp_rhs : (PolyExpr C)^d;
  ivp_y0 : C^d
}.
(* the coefficient type comes from the expected type *)
Arguments Build_APIVP {C d} & ivp_rhs ivp_y0.

(* the polynomials of an expression, with the coefficients mapped by inj; x - y is
   x + (-1) y with -1 in C *)
Section MakeIVP.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} {A : Type} `{A_rawRing : RawRing (A := A)} (inj : C -> A).
Definition make_poly d (p : PolyExpr C) : (@mpoly A d).
Proof.
  induction p.
  - apply (const_to_mpoly d (inj c)).
  - apply (poly_comp1 n).
  - apply (IHp1 + IHp2).
  - apply (IHp1 + const_to_mpoly d (inj (opp 1)) * IHp2).
  - apply (const_to_mpoly d (inj (opp 1)) * IHp).
  - apply (IHp1 * IHp2).
  - apply (npow IHp n).
Defined.
Definition vecp {e} d (p : (PolyExpr C)^e) : (@mpoly A d)^e := tuple_map (make_poly d) p.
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

Lemma inv_factorial_pos k : (![k] : A) == inject_Q (Qmake 1 (fact_pos k)).
Proof.
  rewrite <- inv_fact_inv_factorial. induction k as [|k IH]; [rewrite Q1; reflexivity|].
  cbn [inv_fact]. rewrite IH. unfold inject_nat_inv. rewrite <- archimedean.Qmult. apply injectQ_proper. reflexivity.
Qed.

Lemma invfact_Q n : (![n] : A) == inject_Q (Qmake 1 (Pos.of_nat (fact n))).
Proof.
  rewrite <- inv_fact_inv_factorial. induction n; [simpl; rewrite Q1; reflexivity|].
  simpl inv_fact. rewrite IHn. unfold inject_nat_inv. rewrite <- archimedean.Qmult. apply injectQ_proper.
  change (fact (S n)) with (S n * fact n)%nat. rewrite Nat2Pos.inj_mul by (try lia; apply fact_neq_0). reflexivity.
Qed.

End Reals.
