(* Lemmas from polynomial.v that the main development does not use. *)
From Stdlib Require Import Psatz List ZArith Setoid SetoidList Classes.SetoidClass.
Import ListNotations.
From TR Require Import tuple algebra combinatorics polynomial.
Open Scope algebra_scope.

Section RawPolynomial.
Context `{A_rawRing : RawRing}.

Lemma rev_app1 {X : Type} (l : list X) a : (rev (l ++ [a])) = a :: (rev l).
Proof.
 induction l.
 simpl;auto.
 simpl.
 rewrite IHl;auto.
Defined.
Lemma rev_involutive' {X : Type} (l : list X) : (rev (rev l)) = l.
Proof.
 induction l.
 simpl;auto.
 simpl.
 rewrite rev_app1.
 simpl.
 rewrite IHl;auto.
Defined.

Lemma poly_rev_ind : forall (P : poly -> Type),
P [] -> (forall (x : A) (l : poly), P l -> P (l ++ [x])) -> forall l : poly, P l.
Proof.
 intros.
 replace l with (rev (rev l)) by (apply rev_involutive').
 induction (rev l).
 simpl.
 apply X.
 simpl.
 apply X0;auto.
Defined.

Lemma poly_deriv_exists (p : poly) : {p' : poly | length p' = (length p - 1)%nat /\ forall n, n < length p' -> nth n p' 0 == ntimes (S n) (nth (S n) p 0) }.
Proof.
induction p using poly_rev_ind;[exists [];split;auto; simpl;lia|].
 destruct p.
 - exists [].
   split; auto;simpl;lia.
 - destruct IHp as [p' [P1 P2]].
   simpl in P1.
   rewrite Nat.sub_0_r in P1.
   exists (p' ++ [(ntimes (S (length p))) x]).
   split; [rewrite !length_app, P1;simpl;lia|].
   intros n Hn.
   destruct (Nat.lt_ge_cases n (length p')).
   + rewrite app_nth1;auto.
     rewrite P2;auto.
     simpl.
     rewrite app_nth1;try rewrite <-P1;auto.
     reflexivity.
   + 
     rewrite length_app in Hn.
     simpl in *.
     assert (n = length p') as -> by lia.
     rewrite nth_middle, P1, nth_middle.
     reflexivity.
Defined.
End RawPolynomial.

Section Polynomial.
Context `{A_semiRing : SemiRing}.



Add Ring ARing: ComSemiRingTheory.


Lemma eval_poly2_app1 a an x : eval_poly2 (a ++ cons an nil) x = an * (npow x (length a)) + eval_poly2 a x.
Proof.
  unfold eval_poly2 at 1.
  replace (length (a ++ cons an nil)) with (S (length a)) by (rewrite length_app;simpl;lia).
  simpl.
  rewrite last_last.
  rewrite removelast_last.
  auto.
Qed.

Lemma eval_poly2_app a b x : eval_poly2 (a ++ b) x  == eval_poly2 a x  + npow x (length a) * eval_poly2 b x. 
Proof.
revert a.
induction b as [| b0 b IH];intros.
rewrite app_nil_r;unfold eval_poly2;simpl;ring.
replace (a ++ b0 :: b) with ((a ++ cons b0 nil) ++ b) by (rewrite <-app_assoc;auto).
rewrite IH.
rewrite eval_poly2_app1.
rewrite length_app.
simpl.
rewrite addA, !(addC (eval_poly2 a x)), <-addA.
apply ring_eq_plus_eq;auto.
replace (length a + 1)%nat with (S (length a)) by lia.
simpl.
setoid_replace (b0 * npow x (length a) + x *npow x (length a)*eval_poly2 b x) with (npow x (length a) * (b0 + x * eval_poly2 b x)) by ring.
apply ring_eq_mult_eq;auto.
ring.
replace (b0 :: b) with ((cons b0 nil )++b) by auto.
rewrite IH.
simpl.
unfold eval_poly2.
simpl.
ring.
ring.
Qed.

Lemma eval_eval2 a x : eval_poly a x == eval_poly2 a x.
Proof.
  induction a as [| a0 a]; [unfold eval_poly2;simpl;ring|].
  replace (a0 :: a) with (cons a0 nil ++a) by auto.
  rewrite eval_poly2_app.
  simpl.
  rewrite IHa.
  unfold eval_poly2.
  simpl;ring.
Qed.

Lemma smul_poly lambda p1: {p2 | forall x, eval_poly p2 x == lambda * eval_poly p1 x}.
Proof.
 induction p1 as [| a0 p1' IH]; [exists []; intros;simpl;ring |].
 destruct IH as [p2' H0].
 exists ((lambda * a0) :: p2' ).
 intros.
 simpl.
 setoid_replace (lambda * (a0 + x*eval_poly p1' x)) with (lambda*a0 + x * (lambda * eval_poly p1' x)) by ring.
 rewrite H0;auto.
 ring.
Defined.


Lemma sum_poly p1 p2 : {p3 | forall x, eval_poly p3 x == eval_poly p1 x + eval_poly p2 x}.
Proof.
 exists (sum_polyf p1 p2).
 apply sum_polyf_spec.
Defined.

Lemma sum_poly_ext p1 p2 l1 l2 : {p3 | forall x, eval_poly p3 x == l1 * eval_poly p1 x + l2 * eval_poly p2 x}.
Proof.
 destruct (smul_poly l1 p1) as [lp1 H1].
 destruct (smul_poly l2 p2) as [lp2 H2].
 destruct (sum_poly lp1 lp2) as [p3 H3].
 exists p3.
 intros.
 rewrite H3, H2, H1;auto.
 ring.
Defined.




Lemma mult_coefficients_cons_nth a0 a b n : nth (S n) (mult_coefficients (a0 :: a) b) 0 == a0 * nth (S n) b 0 + convolution_coeff a b n.
Proof.
 destruct (Nat.le_gt_cases (S n) ((length a+length b - 1))%nat).
 - rewrite mult_coefficients_spec; simpl; try lia.
   rewrite convolution_coeff_cons;auto;ring.
- rewrite !nth_overflow;try rewrite length_mult_coefficients;simpl; try lia.
  rewrite convolution_coeff_zero;  [ring | lia].
Qed.


Lemma mult_poly p1 p2 : {p3 | forall x, eval_poly p3 x == eval_poly p1 x * eval_poly p2 x}.
Proof.
 exists (mult_coefficients p1 p2).
 apply mult_coeff_spec.
Defined.

Lemma split_poly p d : {qu | (length (fst qu)) = (min d (length p)) /\ (length (snd qu)) = (length p - d)%nat /\ forall x, eval_poly p x == eval_poly (fst qu) x + npow x d * eval_poly (snd qu) x}.
Proof.
  exists (firstn d p, skipn d p).
  split; [apply length_firstn|split;[apply length_skipn|]].
  intros.
  simpl.
  revert d.
  induction p; intros;[rewrite firstn_nil, skipn_nil;simpl;ring |].
  destruct d; [simpl;ring|].
  rewrite firstn_cons, skipn_cons.
  simpl.
  rewrite (IHp d).
  ring.
Defined.



Lemma monomial_poly a n : {p : poly | forall x, eval_poly p x == a * npow x n}.
Proof.
 exists ((repeat 0 n) ++ [a]).
 intros.
 induction n; [simpl; ring|].
 simpl.
 rewrite IHn.
 ring.
Defined.


Lemma derive_monomial (a : A) (n : nat) : (poly (A:=A)).
Proof.
 destruct n; [apply []|].
 destruct (monomial_poly (ntimes (S n) a) n) as [p P].
 apply p.
Defined.



Lemma convolution_coeff_rec_equiv_nil2 a b i j : b == [] -> convolution_coeff_rec a b j i == 0.
Proof.
 intros.
 induction i;intros.
 simpl.
 replace (j-0)%nat with j by lia.
 rewrite (H0 0%nat).
 destruct j; simpl;ring.
 simpl.
 rewrite IHi.
 rewrite (H0 (S i)).
 simpl;ring.
Qed.    

Lemma shift_poly p1 (c : A) : {p2 | forall x, eval_poly p2 x == eval_poly p1 (x + c)}.
Proof.
  induction p1 as [| a0 p1' IH]; [exists []; intros; simpl; try ring | ].
  destruct IH as [p2 IH].
  destruct (mult_poly [c; 1] p2) as [q Q].
  destruct (sum_poly [a0] q) as [q' Q'].
  exists q'.
  intros.
  rewrite Q', Q, IH.
  simpl.
  ring.
Qed.
 
End Polynomial.

Section MultiRawPoly.
Context `{R_rawRing : RawRing  }.
Lemma mpoly_setoid_spec n  : mpoly_setoid (S n) = (poly_A_setoid (A := (mpoly n))).
Proof.
  induction n.
  simpl.
  unfold poly_A_setoid.
  reflexivity.
  unfold poly_A_setoid.
  unfold mpoly_setoid.
  simpl.
  reflexivity.
Defined.



End MultiRawPoly.

Section PartialDiffAlgebra.
Context `{SemiRing}.
Add Ring ARing: ComSemiRingTheory.
Lemma mult_polyf_length_compat {n} (a b c d : mpoly (S n)) : length a = length b -> length c = length d -> length (mult_polyf a c) = length (mult_polyf b d).
Proof.
  intros.
  unfold mult_polyf.
  destruct c;destruct d.
  destruct a; destruct b; simpl;auto.
  simpl in H2;lia.
  destruct a.
  -  simpl in H1.
     symmetry in H1.
     apply length_zero_iff_nil in H1.
     rewrite H1;simpl;auto.
 - simpl in H2;lia.
- destruct a; destruct b; simpl;auto.
   simpl in H1;lia.
   simpl in H1;lia.
   rewrite !length_mult_coefficients.
   lia.
Qed.

Lemma mpoly_pdiff_comp_cons0 : forall {m n d} (x : mpoly (S m)) y0 (y : @tuple m (mpoly (S n))), poly_pdiff d (mpoly_composition (0:: x : mpoly (S m)) (tuple_cons y0 y)) == mpoly_composition x (tuple_cons y0 y) * poly_pdiff d y0  + y0 * poly_pdiff d (mpoly_composition x (tuple_cons y0 y)).
Proof.
  intros.
  rewrite mpoly_pdiff_comp_cons.
  rewrite composition_zero; try reflexivity.
  rewrite poly_pdiff0.
  rewrite addC, <-addA, add0.
  rewrite addC; reflexivity.
Qed.


End PartialDiffAlgebra.
