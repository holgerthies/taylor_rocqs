(* An element f of a partial differential ring as the Hurwitz series of its partial
   derivatives at a point:  derivatives f a = ev (Dx[a] f)  for a semiring homomorphism ev
   (for polynomials: evaluation at a point).  This map is a ring homomorphism that turns
   pdiff i into the shift by e_i, so it commutes with lie_deriv. *)
From Stdlib Require Import QArith Qpower ZArith List Arith Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean combinatorics tuple polynomial polyivp.
Require Import indexset hurwitz germ formalsolution liederiv formalbound qpower realpowers listsum.

(* the coefficient of x^k of a polynomial *)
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

(* Dx[k] respects equality of the multi-index *)
#[global] Instance derive_helper_proper_full `{PartialDifferentialRing} {d} i :
  Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (derive_rec_helper (d := d) i).
Proof.
  intros a b eq k1 k2 eq'. revert i. induction d; intros; simpl; [rewrite eq; reflexivity|].
  destruct (destruct_tuple_cons k1) as [hd [tl ->]]. destruct (destruct_tuple_cons k2) as [hd' [tl' ->]].
  apply tuple_cons_equiv in eq'. destruct eq'.
  enough (hd = hd') as -> by (apply nth_derivative_proper; setoid_rewrite IHd; try reflexivity; auto).
  simpl in H1; auto.
Defined.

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


(* multi-indices as the tuples used by Dx[k] *)
Fixpoint to_tuple (d : nat) : multi_index d -> nat^d :=
  match d return multi_index d -> nat^d with
  | O => fun _ => 0
  | S d' => fun a => tuple_cons (fst a) (to_tuple d' (snd a))
  end.

Lemma to_tuple_add_unit d i (a : multi_index d) : (i < d)%nat ->
  to_tuple d (idx_add a (idx_unit i)) == to_tuple d a + nth1 d i.
Proof.
  change (idx_add a (idx_unit i)) with (mi_add d a (mi_unit d i)).
  revert i a; induction d as [|d IH]; intros i a Hi; [lia|].
  rewrite mi_add_unit; destruct a as [n b], i as [|i]; cbn [fst snd].
  - change (to_tuple (S d) (n, b) + nth1 (S d) 0) with (tuple_cons n (to_tuple d b) + tuple_cons 1 0).
    rewrite tuple_cons_plus, add0, Nat.add_1_r; reflexivity.
  - change (to_tuple (S d) (n, b) + nth1 (S d) (S i))
      with (tuple_cons n (to_tuple d b) + tuple_cons 0 (nth1 d i)).
    change (to_tuple (S d) (n, mi_add d b (mi_unit d i)))
      with (tuple_cons n (to_tuple d (mi_add d b (mi_unit d i)))).
    rewrite tuple_cons_plus, (IH i b), Nat.add_0_r by lia; reflexivity.
Qed.

Section Derivatives.
Context {P : Type} `{P_pdiff : PartialDifferentialRing (A := P)}.
Context {K : Type} `{K_ring : Ring (A := K)}.
Add Ring KRing : (ComRingTheory (A := K)).
Context (ev : P -> K) `{ev_hom : !SemiRingHom ev} (d : nat).

Definition derivatives (f : P) : H[multi_index d, K] := fun a => ev (Dx[to_tuple d a] f).

#[global] Instance derivatives_proper : Proper (equiv ==> equiv) derivatives.
Proof. intros f g E a; unfold derivatives; apply hom_proper; rewrite E; reflexivity. Qed.

Lemma derivatives_add f g : derivatives (f + g) == derivatives f + derivatives g.
Proof. intros a; unfold derivatives; simpl; rewrite derive_rec_plus; apply hom_add. Qed.

Lemma derivatives_zero : derivatives 0 == 0.
Proof.
  intros a; pose proof (derivatives_add 0 0 a) as E; simpl in E |- *.
  rewrite (derivatives_proper (0 + 0) 0 (add0 0) a) in E.
  setoid_replace (derivatives 0 a) with (derivatives 0 a + derivatives 0 a - derivatives 0 a) by ring.
  rewrite <- E; ring.
Qed.

Lemma derivatives_idx0 f : derivatives f idx0 == ev f.
Proof.
  unfold derivatives, derive_rec; apply hom_proper; generalize 0%nat.
  induction d as [|e IH]; intros i; [reflexivity|].
  change (to_tuple (S e) idx0) with (tuple_cons 0%nat (to_tuple e idx0)).
  rewrite derive_rec_helper_next; apply IH.
Qed.

Lemma derivatives_pdiff i f : (i < d)%nat -> derivatives (pdiff i f) == hurwitz_pdiff i (derivatives f).
Proof.
  intros Hi a; unfold derivatives, hurwitz_pdiff.
  replace (Nat.ltb i idx_dim) with true by (symmetry; apply Nat.ltb_lt; exact Hi).
  rewrite deriv_rec_next_pdiff, to_tuple_add_unit by exact Hi; reflexivity.
Qed.

Lemma derivatives_mul f g : derivatives (f * g) == derivatives f * derivatives g.
Proof.
  intros a; remember (degree a) as n eqn:En; revert f g a En.
  induction n as [|n IH]; intros f g a En.
  - rewrite (mi_degree0_eq d a) by auto; simpl; unfold hurwitz_mul.
    rewrite wsum_splits; cbn [to_mi multi_index_IndexSet]; rewrite mi_wsum0.
    change (mi0 d) with (idx0 (J := multi_index d)); rewrite !derivatives_idx0; apply hom_mul.
  - change (degree a) with (mi_degree d a) in En.
    destruct (mi_pred d a) as [i [b [Hi ->]]]; [lia|].
    change (mi_add d b (mi_unit d i)) with (idx_add (J := multi_index d) b (idx_unit i)) in *.
    assert (En2 : S n = degree (J := multi_index d) (idx_add b (idx_unit i))) by exact En.
    clear En; rewrite degree_add_unit in En2 by exact Hi; injection En2 as En.
    assert (E : forall h, h (idx_add b (idx_unit i)) == hurwitz_pdiff i h b).
    { intros h; unfold hurwitz_pdiff.
      replace (Nat.ltb i idx_dim) with true by (symmetry; apply Nat.ltb_lt; exact Hi); reflexivity. }
    etransitivity; [apply E|]; etransitivity; [|symmetry; apply E].
    rewrite <- (derivatives_pdiff i _ Hi b).
    pose proof (pdiff_mult (A := H[multi_index d, K]) i (derivatives f) (derivatives g) b) as M.
    pose proof (derivatives_proper _ _ (pdiff_mult i f g) b) as N.
    pose proof (derivatives_add (g * D[i] f) (f * D[i] g) b) as A.
    simpl in M, A; rewrite M, N, A, (IH g _ b En), (IH f _ b En).
    pose proof (derivatives_pdiff i f Hi) as Df; pose proof (derivatives_pdiff i g Hi) as Dg.
    simpl; unfold hurwitz_mul; apply add_proper; apply wsum_ext; intros;
      [rewrite (Df _)|rewrite (Dg _)]; reflexivity.
Qed.

Lemma derivatives_sum (f : nat -> P) n : derivatives (sum f n) == sum (fun i => derivatives (f i)) n.
Proof.
  unfold sum; generalize (seq 0 n); intros l; induction l as [|i l IH]; [apply derivatives_zero|].
  cbn [map fold_right]; rewrite derivatives_add, IH; reflexivity.
Qed.

(* derivatives turns the derivative along y' = F(y) into the one along y' = derivatives o F *)
Lemma derivatives_lie_deriv (F : P^d) p :
  derivatives (lie_deriv F p) == lie_deriv (tuple_map derivatives F) (derivatives p).
Proof.
  unfold lie_deriv; rewrite derivatives_sum; apply sum_ext; intros i Hi.
  rewrite derivatives_mul, derivatives_pdiff by exact Hi.
  rewrite (tuple_map_nth derivatives F i 0 0) by exact Hi; reflexivity.
Qed.

Lemma derivatives_iter (F : P^d) p n :
  derivatives (Nat.iter n (lie_deriv F) p)
  == Nat.iter n (lie_deriv (tuple_map derivatives F)) (derivatives p).
Proof.
  induction n as [|n IH]; [reflexivity|]; simpl Nat.iter.
  rewrite derivatives_lie_deriv; unfold lie_deriv at 1 2; apply sum_ext; intros i _.
  rewrite IH; reflexivity.
Qed.
End Derivatives.

(* the coefficient of x^k is (Dx[k] p)(0) / k! *)
Section PolynomialCoefficientDerivative.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing : (ComRingTheory (A := A)).
Local Open Scope algebra_scope.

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
End PolynomialCoefficientDerivative.

(* For polynomials over R and evaluation at 0, derivatives q a = a! * (coefficient a of q),
   so its weighted l1 norm at radius 1 is the sum of the absolute coefficients. *)
Section PolynomialNorm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RRing : (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma factorial_fact n : factorial n == (embNat (fact n) : R).
Proof.
  induction n as [|n IH]; [change (factorial 0) with (1 : R); rewrite embNatQ, <- Q1; reflexivity|].
  change (factorial (S n)) with ((embNat (S n) : R) * factorial n).
  change (fact (S n)) with (S n * fact n)%nat; rewrite IH, nat_mult_compat; reflexivity.
Qed.

Lemma factorialt_to_tuple e (a : multi_index e) : factorialt (to_tuple e a) == (embNat (idx_fact a) : R).
Proof.
  induction e as [|e IH]; [change (factorialt (to_tuple 0 a)) with (1 : R);
    change (idx_fact a) with 1%nat; rewrite embNatQ, <- Q1; reflexivity|].
  destruct a as [n b]; change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
  rewrite factt_cons, IH, factorial_fact.
  change (idx_fact (n, b)) with (fact n * idx_fact b)%nat; rewrite nat_mult_compat; reflexivity.
Qed.

Lemma lsum_filter {X} (h : X -> R) (f : X -> bool) l :
  lsum h l == lsum h (filter f l) + lsum h (filter (fun x => negb (f x)) l).
Proof. induction l as [|x l IH]; simpl; [ring|]; destruct (f x); simpl; rewrite IH; ring. Qed.

Lemma injQ_nonneg (q : Q) : (0 <= q)%Q -> 0 <= (inject_Q q : R).
Proof. intros H. rewrite <- Q0. apply archimedean.Qle, H. Qed.

(* the sum of |c_a| rho^|a| over distinct indices is at most the weighted norm *)
Lemma poly_coeff_sum e (rho : R) (q : @mpoly R e) (L : list (multi_index e)) : 0 <= rho -> NoDup L ->
  lsum (fun a => abs (poly_coeff q (to_tuple e a)) * npow rho (degree a)) L <= poly_norm_w rho q.
Proof.
  intros Hr; revert L; induction e as [|e IHe]; intros L HL.
  - destruct L as [|[] [|[] L]]; simpl.
    + apply abs_nonneg.
    + rewrite add0, mul1; apply le_refl.
    + inversion HL; simpl in *; tauto.
  - revert L HL; induction q as [|c q IHq]; intros L HL.
    + change (poly_norm_w rho (nil : @mpoly R (S e))) with (0 : R); clear HL.
      induction L as [|[n b] L IH]; [apply le_refl|]; cbn [lsum fold_right] in *.
      change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)); rewrite poly_coeff_cons.
      replace (nth n nil 0) with (0 : @mpoly R e) by (destruct n; reflexivity).
      rewrite (poly_coeff0 (d := e) (to_tuple e b)).
      rewrite (proj2 (abs_zero 0) (reflexivity _)).
      rewrite (mulC 0), mul0, addC, add0; exact IH.
    + (* split L into the indices (0, b), from c, and (S n, b), from q *)
      set (P := fun x : multi_index (S e) => fst x =? 0).
      rewrite (lsum_filter _ P L).
      change (poly_norm_w rho (c :: q : @mpoly R (S e))) with (poly_norm_w rho c + rho * poly_norm_w rho (q : @mpoly R (S e))).
      apply le_le_plus_le.
      * assert (E : lsum (fun a : multi_index (S e) => abs (poly_coeff (c :: q : @mpoly R (S e)) (to_tuple (S e) a)) * npow rho (degree a))
                      (filter P L) == lsum (fun b => abs (poly_coeff c (to_tuple e b)) * npow rho (degree b)) (map snd (filter P L))).
        { rewrite lsum_map; apply lsum_ext; intros [n b] Hin; apply filter_In in Hin as [_ H0].
          apply Nat.eqb_eq in H0; simpl in H0; subst n.
          change (to_tuple (S e) (0%nat, b)) with (tuple_cons 0%nat (to_tuple e b)).
          rewrite poly_coeff_cons; reflexivity. }
        rewrite E; apply IHe, NoDup_map_NoDup_ForallPairs; [|apply NoDup_filter, HL].
        intros [n b] [m b'] H1 H2 Eb; apply filter_In in H1 as [_ H1]; apply filter_In in H2 as [_ H2].
        apply Nat.eqb_eq in H1, H2; simpl in *; subst; reflexivity.
      * set (sh := fun x : multi_index (S e) => ((pred (fst x), snd x) : multi_index (S e))).
        assert (E : lsum (fun a : multi_index (S e) => abs (poly_coeff (c :: q : @mpoly R (S e)) (to_tuple (S e) a)) * npow rho (degree a))
                      (filter (fun x => negb (P x)) L)
                    == rho * lsum (fun a => abs (poly_coeff (q : @mpoly R (S e)) (to_tuple (S e) a)) * npow rho (degree a))
                         (map sh (filter (fun x => negb (P x)) L))).
        { rewrite lsum_mul_l, lsum_map; apply lsum_ext; intros [n b] Hin; apply filter_In in Hin as [_ H0].
          destruct n as [|n]; [discriminate|]; unfold sh; cbn [fst snd pred].
          change (to_tuple (S e) (S n, b)) with (tuple_cons (S n) (to_tuple e b)).
          change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
          rewrite !poly_coeff_cons.
          replace (degree ((S n, b) : multi_index (S e))) with (S (degree ((n, b) : multi_index (S e)))) by reflexivity.
          change (npow rho (S (degree ((n, b) : multi_index (S e))))) with (rho * npow rho (degree ((n, b) : multi_index (S e)))).
          simpl nth; rewrite <- !mulA, (mulC (abs _) rho); reflexivity. }
        rewrite E; apply mul_le_compat_pos; [exact Hr|].
        apply IHq, NoDup_map_NoDup_ForallPairs; [|apply NoDup_filter, HL].
        intros [n b] [m b'] H1 H2 Eb; apply filter_In in H1 as [_ H1]; apply filter_In in H2 as [_ H2].
        destruct n, m; try discriminate; unfold sh in Eb; simpl in Eb; injection Eb; intros; subst; reflexivity.
Qed.

Variable d : nat.
Local Notation T := (derivatives (eval_at (0 : R^(S d))) (S d)).

Lemma derivatives_coeff (q : @mpoly R (S d)) a :
  T q a == embNat (idx_fact a) * poly_coeff q (to_tuple (S d) a).
Proof.
  rewrite poly_coeff_deriv; unfold derivatives, eval_at.
  rewrite <- factorialt_to_tuple, <- mulA, fact_invfactt; ring.
Qed.

(* the weight w is a real number with w^n = rho^n for a rational rho *)
Lemma derivatives_l1 (w : R) (rho : Q) (q : @mpoly R (S d)) L : 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> NoDup L ->
  weighted_sum (T q) rho L <= poly_norm_w w q.
Proof.
  intros Hw0 Hw HL; rewrite weighted_sum_lsum; eapply le_trans; [|apply (poly_coeff_sum (S d) _ q L Hw0 HL)].
  apply lsum_le; intros a _; unfold wterm, hurwitz_weight; rewrite derivatives_coeff, abs_mult.
  rewrite (abs_pos (embNat _)) by (rewrite embNatQ, <- Q0; apply Qle; unfold QArith_base.Qle; simpl; lia).
  pose proof (idx_fact_pos a) as Hf; rewrite embNatQ.
  set (k := inject_Z (Z.of_nat (idx_fact a))); set (x := abs (poly_coeff q _)).
  assert (E : QArith_base.Qeq (k * (rho ^ Z.of_nat (degree a) / k)) (rho ^ Z.of_nat (degree a))).
  { unfold k; field; clear k x; revert Hf; generalize (idx_fact a); intros n Hn H.
    unfold QArith_base.Qeq in H; simpl in H; lia. }
  rewrite (mulC (inject_Q k) x), mulA, <- archimedean.Qmult, E, <- Hw; apply le_refl.
Qed.

Lemma poly_norm_zero e rho : poly_norm_w rho (0 : @mpoly R e) == 0.
Proof. destruct e; [apply (proj2 (abs_zero 0)); reflexivity|reflexivity]. Qed.

Lemma poly_norm_one e rho : poly_norm_w rho (1 : @mpoly R e) == 1.
Proof.
  induction e as [|e IH]; [apply abs_pos, le_0_1|].
  transitivity (poly_norm_w rho (1 : @mpoly R e) + rho * 0); [reflexivity|rewrite IH; ring].
Qed.

Lemma poly_norm_var j e rho : 0 <= rho -> poly_norm_w rho (poly_comp1 (m := e) j : @mpoly R e) <= rho.
Proof.
  intros Hr; revert e; induction j as [|j IH]; intros [|e].
  - change (abs (0 : R) <= rho). rewrite (proj2 (abs_zero 0)) by reflexivity; exact Hr.
  - change (poly_norm_w rho (0 : @mpoly R e) + rho * (poly_norm_w rho (1 : @mpoly R e) + rho * 0) <= rho).
    rewrite poly_norm_one, poly_norm_zero.
    assert (E : 0 + rho * (1 + rho * 0) == rho) by ring.
    rewrite E; apply le_refl.
  - change (abs (0 : R) <= rho). rewrite (proj2 (abs_zero 0)) by reflexivity; exact Hr.
  - change (poly_norm_w rho (poly_comp1 (m := e) j : @mpoly R e) + rho * 0 <= rho).
    assert (E : poly_norm_w rho (poly_comp1 (m := e) j : @mpoly R e) + rho * 0 == poly_norm_w rho (poly_comp1 (m := e) j : @mpoly R e)) by ring.
    rewrite E; apply IH.
Qed.

Lemma poly_norm_vec_bound {e} rho (p : (@mpoly R (S d))^e) i : (i < e)%nat -> poly_norm_w rho (tuple_nth i p 0) <= poly_vec_bound_w rho p.
Proof.
  revert i; induction e as [|e IH]; intros i Hi; [lia|].
  destruct (destruct_tuple_cons p) as [p0 [pt ->]]; rewrite poly_vec_bound_w_cons.
  destruct i as [|i]; [rewrite tuple_nth_cons_hd; apply max_le_left|].
  rewrite tuple_nth_cons_tl; eapply le_trans; [apply IH; lia|apply max_le_right].
Qed.

(* (n q)^n <= n! (27/8 q)^n, from n^n 8^n <= 27^n n! *)
Lemma pow_fact_Q (q : Q) n : (0 <= q)%Q ->
  ((inject_Z (Z.of_nat n) * q) ^ Z.of_nat n
   <= inject_Z (Z.of_nat (fact n)) * ((Qmake 27 8) * q) ^ Z.of_nat n)%Q.
Proof.
  intros Hq; rewrite !Qmult_power, Qpow_inject_nat, Qmult_assoc.
  apply Qmult_le_compat_r; [|apply Qpow_nonneg, Hq].
  assert (E : ((Qmake 27 8) ^ Z.of_nat n == inject_Z (Z.of_nat (27 ^ n)) / inject_Z (Z.of_nat (8 ^ n)))%Q).
  { unfold Qdiv; rewrite <- !Qpow_inject_nat, <- Qinv_power, <- Qmult_power; apply Qpower_comp; reflexivity. }
  rewrite E; unfold Qdiv; rewrite Qmult_assoc; apply Qle_shift_div_l.
  - change 0%Q with (inject_Z 0); rewrite <- Zlt_Qlt; pose proof (Nat.pow_nonzero 8 n); lia.
  - rewrite <- !inject_Z_mult, <- Zle_Qle, <- !Nat2Z.inj_mul; pose proof (pow_le_fact' n); lia.
Qed.

(* the n-th derivative of x_j along y' = fs(y) at 0 is bounded by rho (n M / rho)^n,
   M >= the norm of fs with weight rho *)
Theorem poly_iter_bound (fs : (@mpoly R (S d))^(S d)) j w rho M n : (0 < rho)%Q -> 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> (0 <= M)%Q ->
  poly_vec_bound_w w fs <= inject_Q M ->
  abs ((Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0])
  <= inject_Q (rho * (inject_Z (Z.of_nat n) * M / rho) ^ Z.of_nat n).
Proof.
  intros Hr Hw0 Hw HM HF; pose proof (eval_at_hom (K := R) (0 : R^(S d))) as Hev.
  assert (Hw1 : w == inject_Q rho) by (pose proof (Hw 1%nat) as H1; simpl npow in H1; rewrite mul1 in H1; exact H1).
  change ((Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0])
    with (eval_at (0 : R^(S d)) (Nat.iter n (lie_deriv fs) (poly_comp1 j))).
  rewrite <- (derivatives_idx0 (eval_at 0) (ev_hom := Hev) (S d)), (derivatives_iter (eval_at 0) (S d) fs (poly_comp1 j) n idx0).
  pose proof (taylor_coefficient_bound (J := multi_index (S d)) (tuple_map T fs) (T (poly_comp1 j)) rho M rho n) as B.
  eapply le_trans; [apply B; [exact Hr|exact HM| |]|apply le_refl].
  - intros i Hi L HL; change (tuple_nth i (tuple_map T fs) 0) with ((tuple_map T fs)\_i).
    rewrite (tuple_map_nth T fs i 0 0) by exact Hi.
    eapply le_trans; [apply (derivatives_l1 w); [exact Hw0|exact Hw|exact HL]|]; eapply le_trans; [apply poly_norm_vec_bound, Hi|exact HF].
  - intros L HL; eapply le_trans; [apply (derivatives_l1 w); [exact Hw0|exact Hw|exact HL]|].
    rewrite <- Hw1; apply poly_norm_var, Hw0.
Qed.

(* in the form used by the solver:  ![n] |(D^n x_j)(0)| <= rho (27/8 q / rho)^n *)
Corollary poly_coeff_rate (fs : (@mpoly R (S d))^(S d)) j w rho q n : (0 < rho)%Q -> 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> (0 <= q)%Q ->
  poly_vec_bound_w w fs <= inject_Q q ->
  ![n] * abs ((Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0]) <= inject_Q rho * npow (inject_Q (Qmake 27 8 * q / rho)) n.
Proof.
  intros Hr Hw0 Hw Hq HF; rewrite npow_inject_Qpower.
  set (Y := inject_Q ((Qmake 27 8 * q / rho) ^ Z.of_nat n)).
  assert (C : inject_Q (rho * (inject_Z (Z.of_nat n) * q / rho) ^ Z.of_nat n) <= inject_Q rho * ([n]! * Y)).
  { unfold Y; rewrite factorial_fact, embNatQ, <- !archimedean.Qmult; apply archimedean.Qle.
    apply Qmult_le_l; [exact Hr|].
    assert (Hd : (0 <= q / rho)%Q) by (apply Qle_shift_div_l; [exact Hr|rewrite Qmult_0_l; exact Hq]).
    assert (E1 : (inject_Z (Z.of_nat n) * q / rho == inject_Z (Z.of_nat n) * (q / rho))%Q) by (field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
    assert (E2 : (Qmake 27 8 * q / rho == Qmake 27 8 * (q / rho))%Q) by (field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
    rewrite E1, E2; apply pow_fact_Q, Hd. }
  apply (le_trans _ (![n] * (inject_Q rho * ([n]! * Y)))).
  - apply mul_le_compat_pos; [apply invfact_pos|]; eapply le_trans; [apply (poly_iter_bound fs j w rho q n Hr Hw0 Hw Hq HF)|exact C].
  - assert (E : ![n] * (inject_Q rho * ([n]! * Y)) == inject_Q rho * (([n]! * ![n]) * Y)) by ring.
    rewrite E, fact_invfact.
    assert (E1 : inject_Q rho * (1 * Y) == inject_Q rho * Y) by ring.
    rewrite E1; apply le_refl.
Qed.

End PolynomialNorm.
