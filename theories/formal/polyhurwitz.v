(* An element f of a partial differential ring as the Hurwitz series of its partial
   derivatives at a point:  derivatives f a = ev (Dx[a] f)  for a semiring homomorphism ev
   (for polynomials: evaluation at a point).  This map is a ring homomorphism that turns
   pdiff i into the shift by e_i, so it commutes with lie_deriv. *)
From Stdlib Require Import QArith Qpower ZArith List Arith Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean combinatorics tuple polynomial polyivp.
Require Import multiindex normedspace normedalgebra indexset hurwitz hurwitzivp germ formalsolution liederiv formalbound qpower realpowers listsum.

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
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Context (ev : P -> K) `{ev_hom : !SemiRingHom ev} (d : nat).

Definition derivatives (f : P) : H[multi_index d, K] := fun a => ev (Dx[to_tuple d a] f).

#[global] Instance derivatives_proper : Proper (equiv ==> equiv) derivatives.
Proof. intros f g E a; unfold derivatives; apply hom_proper; rewrite E; reflexivity. Qed.

Lemma derivatives_add f g : derivatives (f + g) == derivatives f + derivatives g.
Proof. intros a; unfold derivatives; simpl; rewrite derive_rec_plus; apply hom_add. Qed.

Lemma nth_derivative_zero i k : nth_derivative i (0 : P) k == 0.
Proof. induction k as [|k IH]; simpl; [reflexivity|]. rewrite IH. apply (derivation_zero (pdiff i)). Qed.

Lemma derivatives_zero : derivatives 0 == 0.
Proof.
  intros a; unfold derivatives, derive_rec. transitivity (ev 0); [|apply hom_zero].
  apply hom_proper; generalize 0%nat; induction d as [|e IH]; intros i; [reflexivity|].
  destruct a as [n b]. change (to_tuple (S e) (n, b)) with (tuple_cons n (to_tuple e b)).
  rewrite derive_rec_helper_next, (nth_derivative_proper i n _ _ (IH b (S i))). apply nth_derivative_zero.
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
(* a Hurwitz series is determined by its constant term and its partial derivatives *)
Lemma hurwitz_eq_pdiff (f g : H[multi_index d, K]) :
  f idx0 == g idx0 -> (forall i, (i < d)%nat -> hurwitz_pdiff i f == hurwitz_pdiff i g) -> f == g.
Proof.
  intros E0 Hd a. destruct (Nat.eq_dec (mi_degree d a) 0) as [Z|Nz].
  - rewrite (mi_degree0_eq d a Z). exact E0.
  - destruct (mi_pred d a Nz) as [i [b [Hi ->]]].
    pose proof (Hd i Hi b) as E. unfold hurwitz_pdiff in E.
    replace (Nat.ltb i idx_dim) with true in E by (symmetry; apply Nat.ltb_lt; exact Hi). exact E.
Qed.

Lemma derivatives_one : derivatives 1 == 1.
Proof.
  apply hurwitz_eq_pdiff.
  - rewrite derivatives_idx0, hom_one. simpl. destruct (idx_eq_dec _ _) as [_|C]; [reflexivity|contradiction C; reflexivity].
  - intros i Hi. rewrite <- derivatives_pdiff by exact Hi. rewrite pdiff_one, derivatives_zero.
    symmetry. exact (pdiff_one (A := H[multi_index d, K]) i).
Qed.
End Derivatives.

(* the derivative Dx[a] p at 0 is a! times the coefficient of x^a (over any semiring) *)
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

(* (Dx[a] p)(0) = a! * (coefficient of x^a in p) *)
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

(* For polynomials over a normed algebra E and evaluation at 0, derivatives q a = a! q_a
   (q_a the coefficient of x^a), so the weighted l1 norm of this Hurwitz series is at most
   the weighted coefficient norm mpoly_norm w q = sum_a |q_a| w^|a|. *)
Section PolynomialNorm.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring RRing : (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Local Open Scope algebra_scope.

(* the weighted coefficient norm, with the weight w for each power of a variable *)
Fixpoint mpoly_norm (e : nat) (w : R) : @mpoly E e -> R :=
  match e return @mpoly E e -> R with
  | O => fun c => `|c|
  | S e' => fun p => fold_right (fun c s => mpoly_norm e' w c + w * s) 0 p
  end.

(* the maximum of the norms of the components *)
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
  mpoly_norm (S d) w (tuple_nth i p 0) <= mpoly_vec_norm w p.
Proof.
  revert i; induction e as [|e IH]; intros i Hi; [lia|].
  destruct (destruct_tuple_cons p) as [p0 [pt ->]]; rewrite mpoly_vec_norm_cons.
  destruct i as [|i]; [rewrite tuple_nth_cons_hd; apply max_le_left|].
  rewrite tuple_nth_cons_tl; eapply le_trans; [apply IH; lia|apply max_le_right].
Qed.

(* the sum of |q_a| w^|a| over distinct indices is at most the weighted norm *)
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

(* the coordinate x_j at 0 is the Hurwitz variable *)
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

(* the weight w is a real number with w^n = rho^n for a rational rho *)
Lemma derivatives_l1 (w : R) (rho : Q) (q : @mpoly E (S d)) L : 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> NoDup L ->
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

(* the n+1-st derivative of x_j along y' = fs(y) at 0 is the n-th derivative of fs_j, so it is
   bounded by M (n M / rho)^n for M >= the norm of fs with weight rho *)
Theorem poly_iter_bound (fs : (@mpoly E (S d))^(S d)) j w rho M n : (j < S d)%nat -> (0 < rho)%Q -> 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> (0 <= M)%Q ->
  mpoly_vec_norm w fs <= inject_Q M ->
  `|(Nat.iter (S n) (lie_deriv fs) (poly_comp1 j)).[0]|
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

(* in the form used by the solver:  |(D^n x_j)(0)| / n! <= rho (27/8 q / rho)^n *)
Corollary poly_coeff_rate (fs : (@mpoly E (S d))^(S d)) j w rho q n : (j < S d)%nat -> (0 < rho)%Q -> 0 <= w ->
  (forall n, npow w n == inject_Q (rho ^ Z.of_nat n)) -> (0 <= q)%Q ->
  mpoly_vec_norm w fs <= inject_Q q ->
  `|vscale (![n]) ((Nat.iter n (lie_deriv fs) (poly_comp1 j)).[0])| <= inject_Q rho * npow (inject_Q (Qmake 27 8 * q / rho)) n.
Proof.
  intros Hj Hr Hw0 Hw Hq HF. rewrite norm_scale, (abs_pos (![n])) by apply invfact_pos.
  assert (R0 : 0 <= (inject_Q rho : R)) by (apply inject_Q_nonneg, Qlt_le_weak, Hr).
  destruct n as [|m].
  - cbn [Nat.iter npow]. simpl Nat.iter. rewrite poly_comp1_eval, vec0_nth, alg_zero, norm_vzero, mul0, mul1. exact R0.
  - pose proof (poly_iter_bound fs j w rho q m Hj Hr Hw0 Hw Hq HF) as Bd.
    rewrite npow_inject_Qpower.
    set (Y := inject_Q ((Qmake 27 8 * q / rho) ^ Z.of_nat m) : R).
    (* (m q / rho)^m <= m! (27/8 q / rho)^m *)
    assert (C : inject_Q (q * (inject_Z (Z.of_nat m) * q / rho) ^ Z.of_nat m) <= inject_Q q * ([m]! * Y)).
    { unfold Y; rewrite factorial_fact, embNatQ, <- !archimedean.Qmult; apply archimedean.Qle.
      rewrite !(Qmult_comm q); apply Qmult_le_compat_r; [|exact Hq].
      assert (Hd : (0 <= q / rho)%Q) by (apply Qle_shift_div_l; [exact Hr|rewrite Qmult_0_l; exact Hq]).
      assert (E1 : (inject_Z (Z.of_nat m) * q / rho == inject_Z (Z.of_nat m) * (q / rho))%Q) by (field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
      assert (E2 : (Qmake 27 8 * q / rho == Qmake 27 8 * (q / rho))%Q) by (field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
      rewrite E1, E2; apply pow_fact_Q, Hd. }
    (* m! / (m+1)! <= 1 *)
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
    (* q y^m <= rho y^(m+1) for y = 27/8 q / rho *)
    unfold Y; rewrite <- !archimedean.Qmult; apply archimedean.Qle.
    rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite Qpower_plus' by lia.
    set (y := (Qmake 27 8 * q / rho)%Q). set (P := (y ^ Z.of_nat m)%Q).
    assert (P0 : (0 <= P)%Q) by (apply Qpower_pos, Hd).
    assert (Ey : (rho * (P * y ^ 1) == Qmake 27 8 * q * P)%Q) by (unfold y; simpl; field; apply Qnot_eq_sym, Qlt_not_eq, Hr).
    rewrite Ey, !(Qmult_comm _ P), !(Qmult_comm P). apply Qmult_le_compat_r; [|exact P0].
    apply Qle_trans with (1 * q)%Q; [rewrite Qmult_1_l; apply Qle_refl|]. apply Qmult_le_compat_r; [discriminate|exact Hq].
Qed.
End PolynomialNorm.
