(* Lemmas from algebra.v that the main development does not use. *)
From Stdlib Require Import Psatz List ZArith Setoid SetoidList Classes.SetoidClass.
Import ListNotations.
From TR Require Import tuple algebra.
Open Scope algebra_scope.

Section Sums.
Context `{SemiRing}.
Add Ring ARing : ComSemiRingTheory.

Lemma distrR : forall a b c, mul (add b c) a == add (mul b a) (mul c a).
Proof.
  intros;ring.
Qed.

Lemma mult_sum_exchange_both f g f' g' m: (forall i, i < m -> f i == f' i) -> (forall i, i < m -> g i == g' i) ->   sum  (fun i=> f i * g i) m == sum (fun i => f' i * g' i) m.
Proof.
  intros.
  apply sum_ext.
  intros.
  rewrite H1, H2;auto.
  reflexivity.
Qed.

Lemma double_sum_S_inner f f' g m k :  sum (fun i => (sum (fun j => f i * (f' j * g i j)) (S m))) k ==  sum (fun i => (sum (fun j => f i * (f' j * g i j)) m)) k + sum (fun i => f i * (f' m * g i m)) k.
Proof.
  induction k.
  unfold sum;simpl;ring.
  rewrite !sum_S.
  rewrite !IHk.
  ring.
Qed.

Lemma sum_triple_reorder f f' g m :  sum (fun i => (sum (fun j => f i * (f' j * g i j)) m)) m == sum (fun i => (sum (fun j => f' i * (f j * g j i)) m)) m .
Proof.
  induction m.
  unfold sum;simpl;ring.
  rewrite !sum_S.
  rewrite <-!addA.
  apply ring_eq_plus_eq; try ring.
  rewrite !double_sum_S_inner.
  rewrite !IHm.
  rewrite !addA.
  apply ring_eq_plus_eq; try ring.
  rewrite addC.
  apply ring_eq_plus_eq;apply sum_ext;intros;ring.
Qed.

Lemma sum_triple_reorder_sym f f' g m : (forall i j, g i j == g j i) ->  sum (fun i => (sum (fun j => f i * (f' j * g i j)) m)) m == sum (fun i => (sum (fun j => f' i * (f j * g i j)) m)) m .
Proof.
  intros.
  rewrite sum_triple_reorder.
  apply sum_ext;intros.
  apply sum_ext;intros.
  rewrite H1.
  ring.
Qed.
End Sums.

Lemma pdiff_sum  `{PartialDifferentialRing }  (i : nat) (f : nat -> A) (d : nat) :  pdiff i (sum f (S d)) == sum (fun j => (pdiff i (f j))) (S d).
Proof.
  induction d.
  unfold sum.
  simpl.
  rewrite !add0.
  reflexivity.
  rewrite !(sum_S _ (S d)).
  rewrite !pdiff_plus.
  rewrite IHd.
  reflexivity.
Defined.

Lemma nth_derivative_twice `{PartialDifferentialRing } i (f : A) n1 n2 : (nth_derivative i (nth_derivative i f n1) n2) == (nth_derivative i f (n1+n2)).
Proof.
  induction n2.
  replace (n1+0)%nat with n1 by lia.
  simpl;reflexivity.
  simpl.
  rewrite IHn2.
  replace (n1 + S n2)%nat with (S n1 + n2)%nat by lia.
  simpl.
  reflexivity.
Qed.
Lemma nth_derivative_S_prod1 `{PartialDifferentialRing } (f g : A) i n:  (nth_derivative i (f * g) (S n)) == (nth_derivative i (g * (pdiff i f) ) n) + (nth_derivative i (f* (pdiff i g) ) n).
Proof.
  rewrite nth_derivative_S.  
  rewrite nth_derivative_proper; try apply (pdiff_mult).
  rewrite nth_derivative_plus.
  reflexivity.
Qed.
Lemma derive_rec_sum  `{PartialDifferentialRing }  {m} (k : nat^m) (f : nat -> A) (d : nat) :  derive_rec (sum f (S d)) k == sum (fun j => (derive_rec (f j) k)) (S d).
Proof.
  induction d.
  unfold sum.
  simpl.
  rewrite (add0 (derive_rec (f 0%nat) k)).
  apply derive_rec_proper.
  rewrite add0;reflexivity.
  rewrite !(derive_rec_proper _ _ _ (sum_S _ (S d))).
  rewrite (sum_S _ (S d)).
  rewrite derive_rec_plus.
  rewrite IHd.
  reflexivity.
Defined.

Section RingTheory.
Context `{A_Ring : Ring }.
Add Ring ARing : ComSemiRingTheory.
Lemma ntimes_twice : forall (n :nat) x, (ntimes (2*n) x) == (1+1) * (ntimes n x). 
Proof.
 intros.
 induction n.
 simpl.
 ring.
 replace (2 * S n)%nat with (S ( S (2 * n))) by lia.
 simpl.
 rewrite IHn.
 ring.
Qed.

Lemma npow0 k : npow 0 (S k) == 0.
Proof.
  induction k.
  simpl.
  ring.
  simpl.
  ring.
Qed.
Lemma one_unique x : (forall y, x *y == y) -> x == 1.
Proof.
  intros.
  rewrite <-(H0 1).
  assert (x * x == x * 1) as <- by (rewrite H0;ring).
  rewrite H0.
  reflexivity.
Qed.

End RingTheory.

Section VectorSemiRing.
Context `{SemiRing}.
Lemma tuple_nth_sum {m} (f: nat -> A^m) d i : i < m -> tuple_nth i (sum f d) 0 == sum (fun x => (tuple_nth i (f x) 0)) d.
Proof.
intros.
induction d.
unfold sum;simpl;rewrite vec0_nth;reflexivity.
rewrite !sum_S.
rewrite vec_plus_spec;auto.
rewrite IHd.
reflexivity.
Qed.
End VectorSemiRing.

Section VectorRing.
Context `{Ring}.

Lemma ntimes_nth {d} (x: A^d) n i: i<d -> ntimes n (tuple_nth i x 0) == tuple_nth i (ntimes n x) 0.
Proof.
  intros.
  induction n.
  simpl;rewrite vec0_nth;reflexivity.
  simpl.
  rewrite vec_plus_spec;auto.
  rewrite IHn.
  reflexivity.
Qed.
End VectorRing.

Lemma tuple_nth_nth_derivative_S `{PartialDifferentialRing } {d} n m (t : A^d) i : (n < d)%nat -> tuple_nth n (nth_derivative i t (S m)) 0 == pdiff i (tuple_nth n (nth_derivative i t m) 0).
Proof.
  intros.
  simpl.
  rewrite pdiff_tuple_nth;auto.
  reflexivity.
Defined.

