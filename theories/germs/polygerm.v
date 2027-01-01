(*
   Polynomials as germs

   Definitions:
     mpoly_norm e w q == the weighted l1 norm of a polynomial, the sum of |q_a| w^|a|
     mpoly_vec_norm w p == the maximum of these norms for a tuple of polynomials
     poly_solution_comp i == the i-th component of the formal solution of a polynomial
         problem

   Main results:
     derivatives_l1 : the norm of the series of a polynomial is at most the norm of the
         polynomial
     poly_iter_bound, poly_coeff_rate : the bounds for polynomial right-hand sides
     taylor_map_poly_comp, polynomial_formal_ivp : the formal solution satisfies y_i' =
         F_i(y), y_i(0) = y0_i
     poly_germ_eval : the germ of a polynomial evaluates to the values of the polynomial
     poly_analytic : polynomials are analytic on every domain
*)
From Stdlib Require Import Psatz QArith Qpower Qround ZArith List Arith Lia Permutation.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz formalsolution hurwitzcomp.
Require Import polynomial mpolynomial polydiff polyivp normedspace powerseries germ germeval solutionbounds.
Import ListNotations.

(** * The coefficients of a polynomial *)
Section PolynomialCoefficient.
Context `{RawRing}.

Definition poly_coeff {d} (p : A{x^d}) (k : nat^d) : A.
Proof.
  induction d.
  apply p.
  destruct (destruct_tuple_cons k) as [hd [tl P]].
  apply (IHd (nth hd p 0) tl).
Defined.

Lemma poly_coeff_cons {d} (p : A{x^(S d)}) hd tl : poly_coeff p (tuple_cons hd tl) = poly_coeff (nth hd p 0) tl.
Proof.
  simpl. destruct (destruct_tuple_cons (tuple_cons hd tl)) as [hd' [tl' P]].
  apply tuple_cons_ext in P. destruct P as [-> ->]. reflexivity.
Qed.

End PolynomialCoefficient.

Section PolynomialCoefficientDerivative.
Context `{A_semiRing : SemiRing}.
Add Ring KRing : (ComSemiRingTheory (A := A)).
Local Open Scope algebra_scope.

Lemma poly_coeff0 {d} k : poly_coeff (0 : A{x^d}) k == 0.
Proof.
  induction d; [reflexivity|].
  destruct (destruct_tuple_cons k) as [hd [tl ->]].
  rewrite poly_coeff_cons. destruct hd; apply IHd.
Qed.

Lemma deriv_rec_0 {d e} (k : nat^e) : Dx[k] (0 : A{x^d}) == 0.
Proof.
  enough (forall i, derive_rec_helper i (0 : A{x^d}) k == (0 : A{x^d})) as Hz by (unfold derive_rec; apply Hz).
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

Lemma nth_derivative_poly_spec (p : A{x^1}) k : nth 0 (nth_derivative 0 p k) 0 == ntimes (fact k) (nth k p 0).
Proof.
  revert p. induction k; intros; [simpl; ring|].
  rewrite nth_proper_list by apply nth_derivative_S.
  rewrite IHk. simpl (D[_]_). rewrite derive_poly_nth, <- ntimes_mul.
  replace (fact (S k)) with (fact k * S k)%nat by (simpl; lia). reflexivity.
Qed.

Lemma poly_deriv_coeff {d} (p : A{x^S d}) (a : multi_index (S d)) :
  (Dx[to_tuple (S d) a] p).[0] == ntimes (idx_fact a) (poly_coeff p (to_tuple (S d) a)).
Proof.
  revert p a. induction d; intros p [n b].
  - change (to_tuple 1 (n, b)) with (tuple_cons n (to_tuple 0 b)).
    unfold derive_rec. simpl.
    destruct (destruct_tuple_cons (tuple_cons n (to_tuple 0 b))) as [k0' [kt' P]].
    destruct (tuple_cons_ext _ _ _ _ P) as [<- <-].
    rewrite poly_eval_0, nth_derivative_poly_spec.
    change (idx_fact ((n, b) : multi_index 1)) with (fact n * 1)%nat. rewrite Nat.mul_1_r. reflexivity.
  - change (to_tuple (S (S d)) (n, b)) with (tuple_cons n (to_tuple (S d) b)).
    rewrite poly_coeff_cons. change (idx_fact ((n, b) : multi_index (S (S d)))) with (fact n * idx_fact b)%nat.
    rewrite ntimes_mul, <- IHd.
    clear IHd. revert p. induction n; intros.
    + unfold derive_rec. rewrite derive_rec_helper_next.
      rewrite nth_derivative_0, vec0_cons, eval_tuple_cons_simpl, poly_eval_0, derive_rec_helper_nth0.
      cbn [fact ntimes]. setoid_rewrite add0. reflexivity.
    + rewrite <-deriv_rec_next, IHn.
      setoid_rewrite derive_poly_nth.
      rewrite deriv_rec_ntimes, ntimes_eval, <- ntimes_mul.
      replace (fact (S n)) with (fact n * S n)%nat by (simpl; lia). reflexivity.
Qed.
End PolynomialCoefficientDerivative.

(** * The norm of a polynomial *)
Section PolynomialNorm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RRing : (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Local Open Scope algebra_scope.

Fixpoint mpoly_norm (e : nat) (w : R) : @mpoly E e -> R :=
  match e return @mpoly E e -> R with
  | O => fun c => `|c|
  | S e' => fun p => fold_right (fun c s => mpoly_norm e' w c + w * s) 0 p
  end.

Definition mpoly_vec_norm {d e} (w : R) (p : (@mpoly E (S d))^e) : R.
Proof.
  induction e.
  apply 0.
  destruct (destruct_tuple_cons p) as [p0 [tl P]].
  apply (max (mpoly_norm (S d) w p0) (IHe tl)).
Defined.

Lemma mpoly_vec_norm_cons {d e} w p0 (pt : (@mpoly E (S d))^e) :
  mpoly_vec_norm (e := S e) w (tuple_cons p0 pt) = max (mpoly_norm (S d) w p0) (mpoly_vec_norm w pt).
Proof.
  simpl. destruct (destruct_tuple_cons (tuple_cons p0 pt)) as [p0' [pt' P]] eqn:Ec. setoid_rewrite Ec. clear Ec.
  apply tuple_cons_ext in P. destruct P as [-> ->]. reflexivity.
Qed.

Lemma mpoly_vec_norm_nth {d e} w (p : (@mpoly E (S d))^e) i : (i < e)%nat ->
  mpoly_norm (S d) w (p\_i) <= mpoly_vec_norm w p.
Proof.
  revert i; induction e as [|e IH]; intros i Hi; [lia|].
  destruct (destruct_tuple_cons p) as [p0 [pt ->]]; rewrite mpoly_vec_norm_cons.
  destruct i as [|i]; [rewrite tuple_nth_cons_hd; apply max_le_left|].
  rewrite tuple_nth_cons_tl; eapply le_trans; [apply IH; lia|apply max_le_right].
Qed.

Lemma poly_coeff_sum e (w : R) (q : @mpoly E e) (L : list (multi_index e)) : 0 <= w -> NoDup L ->
  lsum (fun a => `|poly_coeff q (to_tuple e a)| * npow w (degree a)) L <= mpoly_norm e w q.
Proof.
  intros Hr; revert L; induction e as [|e IHe]; intros L HL.
  - destruct L as [|[] [|[] L]]; simpl.
    + apply norm_nonneg.
    + rewrite add0, mul1; apply le_refl.
    + inversion HL; simpl in *; tauto.
  - revert L HL; induction q as [|c q IHq]; intros L HL.
    + change (mpoly_norm (S e) w (nil : @mpoly E (S e))) with (0 : R); clear HL.
      induction L as [|[n b] L IH]; [apply le_refl|]; cbn [lsum fold_right] in *.
      change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)); rewrite poly_coeff_cons.
      replace (nth n nil 0) with (0 : @mpoly E e) by (destruct n; reflexivity).
      rewrite (poly_coeff0 (d := e) (to_tuple e b)), alg_zero, norm_vzero.
      rewrite (mulC 0), mul0, addC, add0; exact IH.
    + set (P := fun x : multi_index (S e) => fst x =? 0).
      rewrite (lsum_filter _ P L).
      change (mpoly_norm (S e) w (c :: q : @mpoly E (S e))) with (mpoly_norm e w c + w * mpoly_norm (S e) w (q : @mpoly E (S e))).
      apply le_le_plus_le.
      * assert (Eq : lsum (fun a : multi_index (S e) => `|poly_coeff (c :: q : @mpoly E (S e)) (to_tuple (S e) a)| * npow w (degree a))
                      (filter P L) == lsum (fun b => `|poly_coeff c (to_tuple e b)| * npow w (degree b)) (map snd (filter P L))).
        { rewrite lsum_map; apply lsum_ext; intros [n b] Hin; apply filter_In in Hin as [_ H0].
          apply Nat.eqb_eq in H0; simpl in H0; subst n.
          change (to_tuple (S e) (0%nat, b)) with (tuple_cons 0%nat (to_tuple e b)).
          rewrite poly_coeff_cons; reflexivity. }
        rewrite Eq; apply IHe, NoDup_map_NoDup_ForallPairs; [|apply NoDup_filter, HL].
        intros [n b] [m b'] H1 H2 Eb; apply filter_In in H1 as [_ H1]; apply filter_In in H2 as [_ H2].
        apply Nat.eqb_eq in H1, H2; simpl in *; subst; reflexivity.
      * set (sh := fun x : multi_index (S e) => ((pred (fst x), snd x) : multi_index (S e))).
        assert (Eq : lsum (fun a : multi_index (S e) => `|poly_coeff (c :: q : @mpoly E (S e)) (to_tuple (S e) a)| * npow w (degree a))
                      (filter (fun x => negb (P x)) L)
                    == w * lsum (fun a => `|poly_coeff (q : @mpoly E (S e)) (to_tuple (S e) a)| * npow w (degree a))
                         (map sh (filter (fun x => negb (P x)) L))).
        { rewrite lsum_mul_l, lsum_map; apply lsum_ext; intros [n b] Hin; apply filter_In in Hin as [_ H0].
          destruct n as [|n]; [discriminate|]; unfold sh; cbn [fst snd pred].
          change (to_tuple (S e) (S n, b)) with (tuple_cons (S n) (to_tuple e b)).
          change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
          rewrite !poly_coeff_cons.
          replace (degree ((S n, b) : multi_index (S e))) with (S (degree ((n, b) : multi_index (S e)))) by reflexivity.
          change (npow w (S (degree ((n, b) : multi_index (S e))))) with (w * npow w (degree ((n, b) : multi_index (S e)))).
          simpl nth; rewrite <- !mulA, (mulC (`|_|) w); reflexivity. }
        rewrite Eq; apply mul_le_compat_pos; [exact Hr|].
        apply IHq, NoDup_map_NoDup_ForallPairs; [|apply NoDup_filter, HL].
        intros [n b] [m b'] H1 H2 Eb; apply filter_In in H1 as [_ H1]; apply filter_In in H2 as [_ H2].
        destruct n, m; try discriminate; unfold sh in Eb; simpl in Eb; injection Eb; intros; subst; reflexivity.
Qed.

Variable d : nat.
Local Notation T := (derivatives (eval_at (0 : E^(S d))) (S d)).

Lemma derivatives_var j : (j < S d)%nat -> T (poly_comp1 j) == hurwitz_var j.
Proof.
  intros Hj. pose proof (eval_at_hom (K := E) (0 : E^(S d))) as Hev. apply (hurwitz_eq_pdiff (S d)).
  - rewrite (derivatives_idx0 (eval_at 0) (ev_hom := Hev) (S d)).
    change (hurwitz_var j idx0) with (hurwitz_const (hurwitz_var (J := multi_index (S d)) (K := E) j)).
    rewrite hurwitz_var_const by exact Hj. unfold eval_at. rewrite poly_comp1_eval, vec0_nth. reflexivity.
  - intros i Hi. rewrite <- (derivatives_pdiff (eval_at 0) (ev_hom := Hev) (S d) i _ Hi).
    destruct (Nat.eq_dec i j) as [->|Ne].
    + rewrite poly_comp_diff1 by exact Hj. rewrite (derivatives_one (eval_at 0) (ev_hom := Hev) (S d)).
      symmetry. apply hurwitz_var_pdiff_same, Hj.
    + rewrite poly_comp_diff0 by exact Ne. rewrite (derivatives_zero (eval_at 0) (ev_hom := Hev) (S d)).
      symmetry. apply hurwitz_var_pdiff_other, Ne.
Qed.

Lemma derivatives_coeff (q : @mpoly E (S d)) a :
  T q a == ntimes (idx_fact a) (poly_coeff q (to_tuple (S d) a)).
Proof. unfold derivatives, eval_at. apply poly_deriv_coeff. Qed.

Lemma derivatives_l1 (w : R) (rho : Q) (q : @mpoly E (S d)) L :
  0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) ->
  NoDup L ->
  weighted_sum (T q) rho L <= mpoly_norm (S d) w q.
Proof.
  intros Hw0 Hw HL.
  change (weighted_sum (T q) rho L) with (lsum (fun a => `|T q a| * inject_Q (hurwitz_weight rho a)) L).
  eapply le_trans; [|apply (poly_coeff_sum (S d) _ q L Hw0 HL)].
  apply lsum_le; intros a _; unfold hurwitz_weight; rewrite derivatives_coeff, ntimes_vscale, norm_scale.
  rewrite <- ntimes_embed, (abs_pos (embNat _)) by (rewrite embNatQ, <- Q0; apply Qle; unfold QArith_base.Qle; simpl; lia).
  pose proof (idx_fact_pos a) as Hf; rewrite embNatQ.
  set (k := inject_Z (Z.of_nat (idx_fact a))); set (x := `|poly_coeff q _|).
  assert (Eq : QArith_base.Qeq (k * (rho ^ Z.of_nat (degree a) / k)) (rho ^ Z.of_nat (degree a))).
  { unfold k; field; clear k x; revert Hf; generalize (idx_fact a); intros n Hn Hz.
    unfold QArith_base.Qeq in Hz; simpl in Hz; lia. }
  rewrite (mulC (inject_Q k) x), mulA, <- archimedean.Qmult, Eq, <- Hw; apply le_refl.
Qed.

Lemma poly_iter_bound (fs : (@mpoly E (S d))^(S d)) j w rho M n : (j < S d)%nat -> (0 < rho)%Q -> 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> (0 <= M)%Q ->
  mpoly_vec_norm w fs <= inject_Q M ->
  `|(Nat.iter (S n) (lie_deriv fs) (poly_comp1 j)).[0%alg]|
  <= inject_Q (M * (inject_Z (Z.of_nat n) * M / rho) ^ Z.of_nat n).
Proof.
  intros Hj Hr Hw0 Hw HM HF; pose proof (eval_at_hom (K := E) (0 : E^(S d))) as Hev.
  assert (L1 : lie_deriv fs (poly_comp1 j) == fs\_j).
  { apply lie_deriv_variable; [exact Hj|apply poly_comp_diff1, Hj|intros i _ Ne; apply poly_comp_diff0, Ne]. }
  assert (It : Nat.iter (S n) (lie_deriv fs) (poly_comp1 j) == Nat.iter n (lie_deriv fs) (fs\_j)).
  { rewrite Nat.iter_succ_r. apply (iter_proper (lie_deriv fs) (D_derivation := lie_deriv_derivation fs)), L1. }
  change ((Nat.iter (S n) (lie_deriv fs) (poly_comp1 j)).[0])
    with (eval_at (0 : E^(S d)) (Nat.iter (S n) (lie_deriv fs) (poly_comp1 j))).
  rewrite It, <- (derivatives_idx0 (eval_at 0) (ev_hom := Hev) (S d)), (derivatives_iter (eval_at 0) (S d) fs (fs\_j) n idx0).
  pose proof (taylor_coefficient_bound (J := multi_index (S d)) (tuple_map T fs) (T (fs\_j)) rho M M n) as B.
  apply B; [exact Hr|exact HM| |].
  - intros i Hi L HL; change (tuple_nth i (tuple_map T fs) 0) with ((tuple_map T fs)\_i).
    rewrite (tuple_map_nth T fs i 0 0) by exact Hi.
    eapply le_trans; [apply (derivatives_l1 w); [exact Hw0|exact Hw|exact HL]|]; eapply le_trans; [apply mpoly_vec_norm_nth, Hi|exact HF].
  - intros L HL; eapply le_trans; [apply (derivatives_l1 w); [exact Hw0|exact Hw|exact HL]|].
    eapply le_trans; [apply mpoly_vec_norm_nth, Hj|exact HF].
Qed.

Corollary poly_coeff_rate (fs : (@mpoly E (S d))^(S d)) j w rho q n :
  (j < S d)%nat ->
  (0 < rho)%Q ->
  0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) ->
  (0 <= q)%Q ->
  mpoly_vec_norm w fs <= inject_Q q ->
  `|![n] *: (Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0%alg]| <= inject_Q rho * npow (inject_Q (Qmake 27 8 * q / rho)) n.
Proof.
  intros Hj Hr Hw0 Hw Hq HF. rewrite norm_scale, (abs_pos (![n])) by apply invfact_pos.
  assert (R0 : 0 <= (inject_Q rho : R)) by (apply inject_Q_nonneg, Qlt_le_weak, Hr).
  destruct n as [|m].
  - cbn [Nat.iter npow]. simpl Nat.iter. rewrite poly_comp1_eval, vec0_nth, alg_zero, norm_vzero, mul0, mul1. exact R0.
  - pose proof (poly_iter_bound fs j w rho q m Hj Hr Hw0 Hw Hq HF) as Bd.
    rewrite npow_inject_Qpower.
    set (Y := inject_Q ((Qmake 27 8 * q / rho) ^ Z.of_nat m) : R).
    assert (C : inject_Q (q * (inject_Z (Z.of_nat m) * q / rho) ^ Z.of_nat m) <= inject_Q q * ([m]! * Y)).
    { unfold Y; rewrite factorial_fact, embNatQ, <- !archimedean.Qmult; apply archimedean.Qle.
      rewrite !(Qmult_comm q); apply Qmult_le_compat_r; [|exact Hq].
      assert (Hd : (0 <= q / rho)%Q) by (apply Qle_shift_div_l; [exact Hr|rewrite Qmult_0_l; exact Hq]).
      assert (E1 : (inject_Z (Z.of_nat m) * q / rho == inject_Z (Z.of_nat m) * (q / rho))%Q) by (field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
      assert (E2 : (Qmake 27 8 * q / rho == Qmake 27 8 * (q / rho))%Q) by (field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
      rewrite E1, E2; apply pow_fact_Q, Hd. }
    assert (F : [m]! * ![S m] <= 1).
    { rewrite factorial_fact, embNatQ, invfact_Q, <- archimedean.Qmult, <- Q1. apply archimedean.Qle.
      unfold QArith_base.Qle; cbn [Qnum Qden QArith_base.Qmult inject_Z].
      assert (P : (0 < fact (S m))%nat) by apply lt_O_fact.
      assert (Zp : Z.pos (Pos.of_nat (fact (S m))) = Z.of_nat (fact (S m))) by (rewrite <- positive_nat_Z, Nat2Pos.id; lia).
      change (1 * Pos.of_nat (fact (S m)))%positive with (Pos.of_nat (fact (S m))). rewrite Zp.
      change (fact (S m)) with (fact m + m * fact m)%nat. lia. }
    assert (Hd : (0 <= Qmake 27 8 * q / rho)%Q) by (apply Qle_shift_div_l; [exact Hr|rewrite Qmult_0_l; apply Qmult_le_0_compat; [discriminate|exact Hq]]).
    assert (Y0 : 0 <= Y) by (apply inject_Q_nonneg, Qpower_pos, Hd).
    apply (le_trans _ (![S m] * (inject_Q q * ([m]! * Y)))).
    { apply mul_le_compat_pos; [apply invfact_pos|exact (le_trans _ _ _ Bd C)]. }
    assert (Eq : ![S m] * (inject_Q q * ([m]! * Y)) == inject_Q q * (([m]! * ![S m]) * Y)) by ring. rewrite Eq.
    apply (le_trans _ (inject_Q q * Y)).
    { apply mul_le_compat_pos; [apply inject_Q_nonneg, Hq|].
      apply (le_trans _ (Y * 1)); [rewrite (mulC _ Y); apply mul_le_compat_pos; [exact Y0|exact F]|rewrite mul1; apply le_refl]. }
    unfold Y; rewrite <- !archimedean.Qmult; apply archimedean.Qle.
    rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite Qpower_plus' by lia.
    set (y := (Qmake 27 8 * q / rho)%Q). set (P := (y ^ Z.of_nat m)%Q).
    assert (P0 : (0 <= P)%Q) by (apply Qpower_pos, Hd).
    assert (Ey : (rho * (P * y ^ 1) == Qmake 27 8 * q * P)%Q) by (unfold y; simpl; field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
    rewrite Ey, !(Qmult_comm _ P), !(Qmult_comm P). apply Qmult_le_compat_r; [|exact P0].
    apply Qle_trans with (1 * q)%Q; [rewrite Qmult_1_l; apply Qle_refl|]. apply Qmult_le_compat_r; [discriminate|exact Hq].
Qed.
End PolynomialNorm.

(** * The formal solution of a polynomial problem *)
Section PolynomialIVP.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.
Abbreviation P := (@mpoly K d).
Variable F : P^d.
Variable y0 : K^d.
#[local] Existing Instance eval_at_hom.

Local Abbreviation taup := (taylor_map (lie_deriv F) (eval_at y0)).
Local Abbreviation expand := (derivatives (eval_at y0) d).
Local Abbreviation tauh := (taylor_map (lie_deriv (tuple_map expand F)) hurwitz_const).

Lemma taylor_map_expand p : taup p == tauh (expand p).
Proof.
  intros n. unfold taylor_map, hurwitz_const.
  rewrite <- (derivatives_iter (eval_at y0) d F p n idx0).
  symmetry. apply derivatives_idx0.
  apply eval_at_hom.
Qed.

Definition poly_solution_comp (i : nat) : H[nat, K] := taup (poly_comp1 i).

Lemma taylor_map_poly_comp p : taup p == hcomp poly_solution_comp (expand p).
Proof.
  rewrite taylor_map_expand, (taylor_map_comp (tuple_map expand F) (expand p)).
  apply hcomp_pdiff_ext. intros i Hi.
  unfold formal_solution_comp, poly_solution_comp.
  rewrite (proj1 (power_series_solution_component _ i Hi)), (proj1 (polynomial_solution_component F y0 i Hi)).
  rewrite (tuple_map_nth expand F i 0 0) by exact Hi. symmetry. apply taylor_map_expand.
Qed.

Lemma polynomial_formal_ivp i : (i < d)%nat ->
  pdiff 0 (poly_solution_comp i) == hcomp poly_solution_comp (expand (F\_i))
  /\ hhead (poly_solution_comp i) == y0\_i.
Proof.
  intros Hi. destruct (polynomial_solution_component F y0 i Hi) as [C H0]. split; [|exact H0].
  unfold poly_solution_comp. rewrite C. apply taylor_map_poly_comp.
Qed.
End PolynomialIVP.

(** * Polynomials as germs *)

#[local] Remove Hints normedspace.scalar_module : typeclass_instances.

Section Box.
Context `{A_semiRing : SemiRing}.
Add Ring BRing : (ComSemiRingTheory (A := A)).
Local Open Scope algebra_scope.

Fixpoint pbound (e : nat) : @mpoly A e -> nat :=
  match e return @mpoly A e -> nat with
  | O => fun _ => O
  | S e' => fun p => Nat.max (length p) (fold_right Nat.max O (map (pbound e') p))
  end.

Lemma pbound_nth e (p : @mpoly A (S e)) i : Nat.le (pbound e (nth i p (0 : @mpoly A e))) (pbound (S e) p).
Proof.
  destruct (Nat.lt_ge_cases i (length p)) as [Hi|Hi].
  - assert (Hm : forall y l, In y l -> (y <= fold_right Nat.max O l)%nat).
    { intros y l; induction l as [|z l IH]; simpl; [tauto|]; intros [->|Hy]; [lia|specialize (IH Hy); lia]. }
    simpl. pose proof (Hm _ _ (in_map (pbound e) _ _ (nth_In p (0 : @mpoly A e) Hi))). lia.
  - rewrite nth_overflow by exact Hi. destruct e; simpl; lia.
Qed.

Fixpoint mi_box (e B : nat) : list (multi_index e) :=
  match e return list (multi_index e) with
  | O => [tt]
  | S e' => list_prod (seq 0 B) (mi_box e' B)
  end.

Fixpoint mi_inbox (e B : nat) : multi_index e -> bool :=
  match e return multi_index e -> bool with
  | O => fun _ => true
  | S e' => fun a => (fst a <? B) && mi_inbox e' B (snd a)
  end.

Lemma mi_box_spec e B a : In a (mi_box e B) <-> mi_inbox e B a = true.
Proof.
  induction e as [|e IH]; [destruct a; simpl; tauto|].
  destruct a as [n b]; simpl. rewrite in_prod_iff, in_seq, IH, andb_true_iff, Nat.ltb_lt.
  split; [intros [[_ H1] H2]; split; [lia|exact H2]|intros [H1 H2]; split; [lia|exact H2]].
Qed.

Lemma mi_box_nodup e B : NoDup (mi_box e B).
Proof.
  induction e as [|e IH]; [repeat constructor; simpl; tauto|].
  apply NoDup_list_prod; [apply seq_NoDup|exact IH].
Qed.

Lemma mi_inbox_degree e B a : mi_inbox e B a = true -> (mi_degree e a <= e * B)%nat.
Proof.
  induction e as [|e IH]; [simpl; lia|].
  destruct a as [n b]; simpl; rewrite andb_true_iff, Nat.ltb_lt; intros [Hn Hb].
  specialize (IH b Hb); lia.
Qed.

Lemma coeff_outside e (q : @mpoly A e) B a : (pbound e q <= B)%nat -> mi_inbox e B a = false ->
  poly_coeff q (to_tuple e a) == 0.
Proof.
  revert q; induction e as [|e IH]; intros q Hq Ha; [discriminate|].
  destruct a as [n b]; change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
  rewrite poly_coeff_cons; simpl in Ha.
  destruct (n <? B) eqn:Hn; simpl in Ha.
  - apply IH; [eapply Nat.le_trans; [apply pbound_nth|exact Hq]|exact Ha].
  - apply Nat.ltb_ge in Hn. rewrite nth_overflow by (simpl in Hq; lia). apply poly_coeff0.
Qed.

Fixpoint monomial_value (e : nat) (f : nat -> A) : multi_index e -> A :=
  match e return multi_index e -> A with
  | O => fun _ => 1
  | S e' => fun a => npow (f O) (fst a) * monomial_value e' (fun i => f (S i)) (snd a)
  end.

Lemma monomial_value_ext e f g a : (forall i, (i < e)%nat -> f i == g i) -> monomial_value e f a == monomial_value e g a.
Proof.
  revert f g; induction e as [|e IH]; intros f g Hfg; [reflexivity|].
  destruct a as [n b]; simpl. apply ring_eq_mult_eq; [|apply IH; intros i Hi; apply Hfg; lia].
  induction n as [|n IHn]; simpl; [reflexivity|]. apply ring_eq_mult_eq; [apply Hfg; lia|exact IHn].
Qed.

Lemma npow_add_splits (x y : A) n : npow (x + y) n == wsum (nat_splits n) (fun b c => npow x b * npow y c).
Proof.
  induction n as [|n IH]; [cbn; ring|].
  rewrite nat_splits_succ. cbn [npow]. rewrite IH, wsum_mul_l. apply wsum_ext. intros b c. cbn [npow]. ring.
Qed.

Lemma monomial_value_add e (f g : nat -> A) a :
  monomial_value e (fun i => f i + g i) a == wsum (mi_splits e a) (fun b c => monomial_value e f b * monomial_value e g c).
Proof.
  revert f g a; induction e as [|e IH]; intros f g a; [cbn; ring|].
  rewrite mi_wsum_S. cbn [monomial_value fst snd]. rewrite IH, npow_add_splits, wsum_mul_r.
  apply wsum_ext. intros b c. rewrite wsum_mul_l. apply wsum_ext. intros b' c'. ring.
Qed.

Lemma monomial_value_const e (r : A) a : monomial_value e (fun _ => r) a == npow r (mi_degree e a).
Proof. induction e as [|e IH]; [reflexivity|]. destruct a as [n b]. cbn [monomial_value mi_degree fst snd]. rewrite IH, npow_plus. reflexivity. Qed.

Lemma eval_cons_sum e (p : @mpoly A (S e)) hd (tl : A^e) B : (length p <= B)%nat ->
  p.[tuple_cons hd tl] == lsum (fun i => (nth i p (0 : @mpoly A e)).[tl] * npow hd i) (seq 0 B).
Proof.
  revert B; induction p as [|p0 p IH]; intros B HB.
  - change ((([] : @mpoly A (S e)) : @mpoly A (S e)).[tuple_cons hd tl]) with ((0 : @mpoly A (S e)).[tuple_cons hd tl]).
    rewrite zero_poly_eval.
    symmetry; apply lsum_zero; intros i _. destruct i; simpl; rewrite zero_poly_eval; ring.
  - destruct B as [|B]; [simpl in HB; lia|].
    rewrite eval_tuple_cons. simpl seq; simpl lsum. rewrite <- seq_shift, lsum_map.
    rewrite (IH B) by (simpl in HB; lia). rewrite lsum_mul_l.
    simpl nth; simpl npow. apply ring_eq_plus_eq; [ring|].
    apply lsum_ext; intros i _; ring.
Qed.

Lemma eval_box e (q : @mpoly A e) (x : A^e) B : (pbound e q <= B)%nat ->
  q.[x] == lsum (fun a => poly_coeff q (to_tuple e a) * monomial_value e (fun i => x\_i) a) (mi_box e B).
Proof.
  revert q x; induction e as [|e IH]; intros q x Hq.
  { cbn [mi_box lsum fold_right monomial_value]. rewrite mul1, add0. reflexivity. }
  destruct (destruct_tuple_cons x) as [hd [tl ->]].
  rewrite (eval_cons_sum e q hd tl B) by (simpl in Hq; lia).
  symmetry; etransitivity; [apply (lsum_list_prod_nested (X := nat) (Y := multi_index e))|]; symmetry.
  apply lsum_ext; intros i _.
  rewrite (IH (nth i q (0 : @mpoly A e)) tl) by (eapply Nat.le_trans; [apply pbound_nth|exact Hq]).
  rewrite mulC, lsum_mul_l. apply lsum_ext; intros b _.
  change (to_tuple (S e) (i, b)) with (tuple_cons i (to_tuple e b)); rewrite poly_coeff_cons.
  cbn [monomial_value fst snd]; rewrite tuple_nth_cons_hd.
  rewrite (monomial_value_ext e (fun j => tuple_nth (S j) (tuple_cons hd tl) 0) (fun j => tuple_nth j tl 0) b)
    by (intros j _; rewrite tuple_nth_cons_tl; reflexivity).
  rewrite <- !mulA, (mulC (npow hd i)); reflexivity.
Qed.

End Box.

Section Shift.
Context `{A_semiRing : SemiRing}.
Add Ring ShiftRing : (ComSemiRingTheory (A := A)).
Local Open Scope algebra_scope.

Lemma eval_tuple_rec_nth {n m} (qs : @tuple n (@mpoly A m)) xs j : (j < n)%nat ->
  (eval_tuple_rec qs xs)\_j == (qs\_j).[xs].
Proof.
  revert j. induction n; intros j J; [lia|].
  destruct (destruct_tuple_cons qs) as [q0 [qs' ->]]. rewrite eval_tuple_rec_cons.
  destruct j.
  - rewrite !tuple_nth_cons_hd. reflexivity.
  - rewrite !tuple_nth_cons_tl. apply IHn. lia.
Qed.

Lemma shift_mpoly_eval {d e} (p : (@mpoly A (S d))^e) y0 i (x : A^(S d)) : (i < e)%nat ->
  ((shift_mpoly p y0)\_i).[x] == (p\_i).[y0 + x].
Proof.
  intros Hi. unfold shift_mpoly. destruct seq_to_tuple as [z Hz].
  rewrite (tuple_map_nth _ _ _ _ 0) by exact Hi. rewrite mpoly_composition_spec.
  apply (pmeval_proper2 _ _ _ (reflexivity _)). apply (tuple_nth_ext' _ _ 0 0). intros m Hm.
  rewrite eval_tuple_rec_nth, Hz by auto. rewrite mpoly_add_spec, poly_comp1_eval, const_to_mpoly_eval.
  rewrite vec_plus_spec by auto. ring.
Qed.
End Shift.

Section PolyGerm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring PGRing : (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Add Ring PGERing : (ComSemiRingTheory (A := E)).
Local Open Scope algebra_scope.

Variable d : nat.
Local Notation T := (derivatives (eval_at (0 : E^(S d))) (S d)).

Lemma act_mono_value e f a (y : E) : act_mono e f a y == monomial_value e f a * y.
Proof.
  assert (P : forall k n (z : E), act_pow k n z == npow k n * z).
  { intros k n z. induction n as [|n IHn]; simpl; [ring|]. change (act k (act_pow k n z)) with (k * act_pow k n z).
    rewrite IHn; ring. }
  revert f y; induction e as [|e IH]; intros f y; simpl; [ring|].
  rewrite P, IH; ring.
Qed.

Lemma poly_term (c : multi_index (S d) -> E) (q : @mpoly E (S d)) (x : E^(S d)) a : c a == T q a ->
  germ_term (J := multi_index (S d)) c x a
  == poly_coeff q (to_tuple (S d) a) * monomial_value (S d) (fun i => x\_i) a.
Proof.
  intros Hc. unfold germ_term; cbn [to_mi idx_dim multi_index_IndexSet].
  rewrite act_mono_value, Hc, derivatives_coeff.
  rewrite (monomial_value_ext (S d) _ (fun i => tuple_nth i x 0) a) by (intros i Hi; apply (tuple_nth_ext2 x x); [reflexivity|exact Hi]).
  assert (F : inv_idx_fact (J := multi_index (S d)) a * ntimes (idx_fact a) 1 == (1 : R)).
  { rewrite <- ntimes_embed. rewrite inv_idx_fact_eq, embNatQ, <- archimedean.Qmult, <- Q1; apply injectQ_proper.
    rewrite Qmult_comm; apply Qmult_inv_r. pose proof (idx_fact_pos a) as P.
    intros Ez; unfold QArith_base.Qeq in Ez; cbn [Qnum Qden inject_Z] in Ez; lia. }
  rewrite <- ntimes_mult, ntimes_vscale, <- vscale_mul, F, vscale1. apply mulC.
Qed.

Lemma in_degrees_lt (a : multi_index (S d)) N :
  In a (flat_map of_degree (seq 0 N)) <-> (mi_degree (S d) a < N)%nat.
Proof.
  rewrite in_flat_map; split.
  - intros [n [Hn Ha]]; apply in_seq in Hn; apply of_degree_spec in Ha.
    change (degree a) with (mi_degree (S d) a) in Ha; lia.
  - intros Hl; exists (mi_degree (S d) a); split; [apply in_seq; lia|apply of_degree_spec; reflexivity].
Qed.

Lemma poly_germ_partial (g : germ (J := multi_index (S d)) (E := E)) q :
  (forall a, germ_coeffs g a == T q a) -> forall (x : E^(S d)) N, (S d * pbound (S d) q < N)%nat ->
  germ_partial g x N == q.[x].
Proof.
  intros Hg x N HN; set (B := pbound (S d) q).
  set (h a := poly_coeff q (to_tuple (S d) a) * monomial_value (S d) (fun i => tuple_nth i x 0) a).
  transitivity (lsum h (flat_map of_degree (seq 0 N))).
  { unfold germ_partial, germ_block. rewrite vsum_list_lsum, lsum_flat_map.
    apply lsum_ext; intros n _. rewrite vsum_list_lsum. apply lsum_ext; intros a _. apply poly_term, Hg. }
  rewrite (eval_box (S d) q x B) by reflexivity.
  rewrite (lsum_filter h (mi_inbox (S d) B)).
  rewrite (lsum_zero h (filter (fun a => negb (mi_inbox (S d) B a)) _)), add0.
  - apply lsum_perm, NoDup_Permutation; [apply NoDup_filter, of_degrees_nodup|apply mi_box_nodup|].
    intros a; rewrite filter_In, in_degrees_lt, mi_box_spec; split; [tauto|].
    intros Ha; split; [pose proof (mi_inbox_degree _ _ _ Ha); lia|exact Ha].
  - intros a Ha; apply filter_In in Ha as [_ Ha]; apply negb_true_iff in Ha.
    unfold h; rewrite (coeff_outside (S d) q B a) by (unfold B; lia || exact Ha); ring.
Qed.

Lemma poly_germ_eval (g : germ (J := multi_index (S d)) (E := E)) q :
  (forall a, germ_coeffs g a == T q a) ->
  forall (x : E^(S d)) Hx, germ_eval g x Hx == q.[x].
Proof.
  intros Hg x Hx. set (N0 := S (S d * pbound (S d) q)).
  set (v := germ_eval g x Hx). set (M := germ_bound g).
  assert (A : `|vsub v (q.[x])| <= 0).
  { apply le_of_inv2; intros m. set (k := Z.to_nat (Qceiling M)).
    pose proof (germ_eval_spec g x Hx (k + m + N0)) as S.
    rewrite (poly_germ_partial g q Hg x (k + m + N0)) in S by (unfold N0; lia).
    rewrite addC, add0. apply (le_trans _ _ _ S).
    assert (M0 : 0 <= (inject_Q M : R)) by (rewrite <- Q0; apply Qle, (germ_bound_nonneg g)).
    apply (le_trans _ (npow inv2 (k + m) * inject_Q M)).
    - apply mul_le_le_compat_pos; [apply npow_pos, inv2_pos|exact M0|apply npow_inv2_anti; lia|apply le_refl].
    - rewrite npow_plus, (mulC (npow inv2 k)), mulA.
      rewrite <- (mul1 (npow (inv2 : R) m)) at 2.
      apply mul_le_compat_pos; [apply npow_pos, inv2_pos|apply inv2_ceiling]. }
  assert (Z : vsub v (q.[x]) == vzero) by (apply norm_zero, le_anti_sym; [exact A|apply norm_nonneg]).
  transitivity (vadd (vsub v (q.[x])) (q.[x])).
  - unfold vsub. rewrite vaddA, (vaddC (vopp _)), vaddI, vadd0. reflexivity.
  - rewrite Z, vaddC, vadd0. reflexivity.
Qed.

(* around c, q is given by the germ of the shifted polynomial q(x + c) *)
Theorem poly_analytic (q : @mpoly E (S d)) D : analytic_on (J := multi_index (S d)) (K := E) D (fun x => q.[x]).
Proof.
  intros c _. set (r := (shift_mpoly (tuple_cons q nil_tuple) c)\_0).
  assert (B : l1_bounded (T r) 1 (qupper (mpoly_norm (S d) (inject_Q 1) r))).
  { intros L HL. apply (le_trans _ _ _ (derivatives_l1 d (inject_Q 1) 1 r L (inject_Q_nonneg 1 ltac:(discriminate)) (npow_inject_Qpower 1) HL)), qupper_spec. }
  exists {| germ_coeffs := T r; germ_radius := 1; germ_bound := qupper (mpoly_norm (S d) (inject_Q 1) r); germ_radius_pos := eq_refl; germ_l1 := B |}.
  intros x Hx _. rewrite (poly_germ_eval _ r) by reflexivity. unfold r. rewrite shift_mpoly_eval, tuple_nth_cons_hd by lia.
  apply (pmeval_proper2 _ _ _ (reflexivity _)). apply (tuple_nth_ext' _ _ 0%V 0%V). intros j Hj.
  rewrite (tuple_nth_default (c + (x - c)%V) j 0%V 0 Hj), vec_plus_spec, alg_add by exact Hj.
  rewrite <- (tuple_nth_default (x - c)%V j 0%V 0 Hj), <- (tuple_nth_default c j 0%V 0 Hj), vsub_nth by exact Hj.
  rewrite vaddC. apply vadd_vsub.
Qed.
End PolyGerm.
