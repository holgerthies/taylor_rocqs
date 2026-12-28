(*
   Derivatives of polynomials

   Definitions:
     derive_poly == the derivative of a univariate polynomial
     poly_pdiff i p == the partial derivative of p with respect to x_i

   Instances:
     mpoly_pdiffring == polynomials in d variables as a partial differential semiring

   Main results:
     poly_product_rule : the product rule for univariate polynomials
     mpoly_pdiff_chain : the chain rule for the composition of polynomials
*)
From Stdlib Require Import Psatz ZArith SetoidList List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra polynomial mpolynomial.

Import ListNotations.

Section Derivative.
Context `{A_rawRing : RawRing}.
Local Abbreviation poly := (@poly A).

Fixpoint derive_fast_helper (p: poly) (n : A) : poly :=
  match p with
  | nil => nil
  | a :: l =>  (n * a) ::  (derive_fast_helper l (n +1))
 end.

Definition derive_fast  (p : poly) : poly := derive_fast_helper (tl p) 1.

Lemma derive_fast_helper_length (p : poly) x : length (derive_fast_helper p x) = (length p )%nat.
Proof.
  revert x.
  induction p;intros;simpl.
  reflexivity.
  rewrite IHp.
  reflexivity.
Qed.

Lemma derive_fast_length (p : poly) : length (derive_fast p) = (length p - 1)%nat.
Proof.
  unfold derive_fast.
  rewrite derive_fast_helper_length.
  destruct p; simpl;try reflexivity;lia.
Qed.

Definition derive_poly p := derive_fast p.
End Derivative.

Section DifferentialRing.
Context `{R_semiRing : SemiRing }.

Add Ring RRing: ComSemiRingTheory.
Add Ring PRing: (ComSemiRingTheory (A := @poly A)).

Lemma derive_poly_length (a : (@poly A)) : length (derive_poly a) = (length a - 1)%nat.
Proof.
  apply derive_fast_length.
Qed.

Lemma derive_fast_helper_nth p x :forall n,  nth n (derive_fast_helper p x) 0 == (x+ntimes n 1)*nth n p 0.
Proof.
 intros n.
 assert (n < length p \/ length p <= n) by lia.
 destruct H0.
 2: {
    rewrite !nth_overflow;auto.
    ring.
    rewrite derive_fast_helper_length;auto.
 }
 revert x.
 generalize dependent n.
 induction p;intros;simpl in H0; try lia.
 simpl derive_fast_helper.
 destruct n.
 simpl.
 ring.
 assert (n < length p ) by lia.
 simpl.
 rewrite IHp;try lia.
 ring.
Qed.    

Lemma derive_poly_nth (a : @poly A) (n : nat) : nth n (derive_poly a) 0  == ntimes (S n) (nth (S n) a 0).
Proof.
  unfold derive_poly,derive_fast.
  rewrite derive_fast_helper_nth.
  simpl.
  destruct a.
  simpl.
  destruct n;rewrite ntimes_zero;ring.
  simpl.
  ring_simplify.
  rewrite mulC.
  rewrite <-ntimes_mult.
  rewrite mul1.
  ring.
Qed.

Lemma derive_poly_cons a0 a1 a : derive_poly (a0 :: a1 :: a) == sum_polyf (a1 :: a) (0 :: (derive_poly (a1 :: a))).
Proof.
  apply (nth_ext_A _ _ 0 0).
Opaque derive_poly.
  rewrite length_sum_coefficients;simpl;rewrite !derive_poly_length;simpl;try lia.
  intros.
  rewrite sum_coefficient_nth.
  destruct n;simpl; rewrite !derive_poly_nth;simpl;ring.
Transparent derive_poly.
Qed.

Lemma derive_poly_cons1 a0 a : derive_poly (a0 :: a) == sum_polyf a (0 :: (derive_poly a)).
Proof.
  intros n0.
  rewrite sum_coefficient_nth.
  destruct n0;simpl; rewrite !derive_poly_nth;simpl;ring.
Qed.

Lemma derive_nil : derive_poly [] = [].
Proof.
  apply length_zero_iff_nil.
  rewrite derive_poly_length.
  simpl;lia.
Qed.

Lemma derive_const  a : derive_poly [a] = [].
Proof.
  apply length_zero_iff_nil.
  rewrite derive_poly_length; simpl; lia.
Qed.

#[global] Instance derive_poly_proper : (Proper (SetoidClass.equiv ==> SetoidClass.equiv) derive_poly).
Proof.
  intros a b H0 n.
  rewrite !derive_poly_nth.
  apply ntimes_proper.
  apply nth_proper_list;auto.
Defined.

Lemma poly_scalar_mult_deriv a b : derive_poly (mult_polyf [a] b) == mult_polyf [a] (derive_poly b).
Proof.
  destruct b.
  rewrite mult_polyf_nil1.
  rewrite derive_nil.
  rewrite mult_polyf_nil1;reflexivity.
  destruct b.
  rewrite derive_const.
  unfold mult_polyf.
  intros n.
  destruct n;simpl;reflexivity.
  apply (nth_ext_A _ _ 0 0).
  unfold mult_polyf.
  destruct (derive_poly (a0 :: a1 :: b)) eqn:E.
  apply length_zero_iff_nil in E;rewrite derive_poly_length in E; simpl in E;lia.
  rewrite <-E; clear E.
  rewrite derive_poly_length.
  rewrite !length_mult_coefficients.
  rewrite derive_poly_length.
  simpl;lia.
  intros.
  rewrite derive_poly_nth.
  rewrite !mult_polyf_convolution.
  rewrite convolution_coeff_cons.
  unfold convolution_coeff at 1.
  rewrite convolution_coeff_rec_nil.
  rewrite <-mult_coefficients_convolution.
  rewrite mult_coefficients_single.
  rewrite derive_poly_nth.
  rewrite ntimes_plus, ntimes_zero, ntimes_mult.
  ring.
Qed.

Lemma derive_poly_const_independent a0 a : derive_poly (a0 :: a) == derive_poly (0 :: a).
Proof.
  destruct a.
  rewrite !derive_const;auto; try reflexivity.
  rewrite !derive_poly_cons;try reflexivity.
Qed.

Lemma poly_sum_rule a b : derive_poly (sum_polyf a b) == sum_polyf (derive_poly a) (derive_poly b).
Proof.
  apply (nth_ext_A _ _ 0 0).
   rewrite derive_poly_length;unfold add;simpl;rewrite !length_sum_coefficients, !derive_poly_length; lia.
  intros;rewrite derive_poly_nth.
  rewrite !sum_coefficient_nth,  !derive_poly_nth, ntimes_plus;ring.
Qed.

Lemma poly_product_rule a b :  derive_poly (mult_polyf a b) == sum_polyf (mult_polyf a (derive_poly b)) (mult_polyf b (derive_poly a)).
Proof.
  revert b.
  induction a as [|a0 a].
  - intros;simpl.
    unfold derive_poly.
    unfold derive_fast.
    simpl.
     rewrite mult_polyf_nil1;auto.
    intros n;reflexivity. 
  - intros;destruct a as [| r a].
    rewrite poly_scalar_mult_deriv, derive_const, mult_polyf_nil1,sum_poly0;auto;reflexivity.
    destruct b as [|r0 b].
    rewrite  derive_nil,mult_polyf_nil1, mult_polyf_nil2, derive_nil, sum_poly0;auto;reflexivity.
    destruct b as [|r1 b].
    {
      rewrite mult_poly_sym, derive_const.
      rewrite poly_scalar_mult_deriv, mult_polyf_nil1, sum_poly_sym, sum_poly0;auto;reflexivity.
    }
    destruct a as [| a1 a].
    {
      remember (r0 :: r1 :: b) as p1.
      rewrite derive_poly_cons.
      rewrite derive_const.
      apply (nth_ext_A _ _ 0 0).
      rewrite Heqp1.
      unfold mult_polyf.
      rewrite derive_poly_length, length_sum_coefficients, !length_mult_coefficients.
      unfold sum_polyf.
      destruct (derive_poly (r0 :: r1 :: b)) eqn:E.
      apply length_zero_iff_nil in E; rewrite derive_poly_length in E;simpl in E;lia.
      rewrite <-E; clear E.
      remember mult_coefficients as f.
      simpl.
      rewrite Heqf.
      rewrite !length_mult_coefficients, derive_poly_length;simpl.
      destruct (length b + 1)%nat eqn:e; simpl; try lia.
      intros.
      rewrite derive_poly_nth, sum_coefficient_nth, !mult_polyf_convolution,<-!mult_coefficients_convolution.
      rewrite ntimes_proper; [|apply nth_proper_list;apply mult_coefficient_cons';rewrite Heqp1;discriminate].
      rewrite (nth_proper_list n);[|apply mult_coefficient_cons';try (rewrite Heqp1;rewrite <-length_zero_iff_nil; rewrite derive_poly_length;simpl;lia )].

      rewrite !sum_coefficient_nth.
      assert ( nth n (mult_coefficients p1 (sum_polyf [r] [0])) 0
==  nth n (mult_coefficients (sum_polyf [r] [0]) p1) 0) as -> by (rewrite nth_proper_list; try apply mult_coefficients_sym;try reflexivity).
      simpl.
      rewrite !mult_coefficients_single.
      rewrite !derive_poly_nth.
      destruct n;simpl;try ring.
      rewrite mult_coefficients_single.
      rewrite !derive_poly_nth.
      simpl.
      rewrite !ntimes_plus, !ntimes_mult.
      ring.
    }
    remember (r1 :: b) as b1.
    remember (a1:: a) as a1'.
    rewrite mult_poly_cons.
    rewrite poly_sum_rule.
    rewrite mult_polyf_shift_switch.
    rewrite IHa.
    pose proof (mult_poly_cons a0 (r :: a1')).
    intros n.
    rewrite sum_coefficients_proper; [|apply poly_scalar_mult_deriv | reflexivity].

    rewrite (sum_poly1_proper (mult_polyf (r0::b1) _ )); try apply H0.
    apply nth_proper_list.
    clear n.
    rewrite sum_poly_assoc.
    apply sum_coefficients_proper; try reflexivity.
    rewrite (derive_poly_const_independent a0).
    intros n.
    rewrite sum_poly1_proper; [| apply mult_poly2_proper;try apply derive_poly_cons].
    rewrite (sum_poly2_proper (mult_polyf (0 :: r :: a1') _)); [| apply mult_poly2_proper;try apply derive_poly_cons].
    rewrite sum_poly1_proper; [| apply mult_poly_distr].
    apply nth_proper_list.
    clear n.
    rewrite !mult_poly_distr.
    rewrite <-(sum_poly_assoc (mult_polyf (0 :: _) _)).
    intros n.
    rewrite (sum_poly1_proper (mult_polyf (r0 :: b1) _));try apply (sum_poly_sym _ (mult_polyf (r0 :: b1) (r :: a1'))).
    apply nth_proper_list; clear n.
    rewrite !sum_poly_assoc.
    apply sum_coefficients_proper.
    rewrite mult_poly_sym;reflexivity.
    rewrite Heqb1.
    apply sum_coefficients_proper.
    destruct (derive_poly (r0 :: r1 :: b)) eqn:E.
    apply length_zero_iff_nil in E; rewrite derive_poly_length in E;simpl in E;lia.
    clear E.
    rewrite <-mult_polyf_shift_switch;reflexivity.
    rewrite Heqa1'.
    destruct (derive_poly (r :: a1 :: a)) eqn:E.
    apply length_zero_iff_nil in E; rewrite derive_poly_length in E;simpl in E;lia.
    rewrite mult_polyf_shift_switch;reflexivity.
Qed.
End DifferentialRing.

Section PartialDiffAlgebra.

Context `{SemiRing}.
Add Ring ARing: ComSemiRingTheory.
(* index 0 is the outer variable; the other derivatives act on the coefficients *)
Fixpoint poly_pdiff {n} (d : nat) {struct d} : @mpoly A n -> @mpoly A n :=
  match d with
  | 0 => match n return @mpoly A n -> @mpoly A n with
         | 0 => fun _ => 0
         | S n' => fun p => derive_poly p
         end
  | S d' => match n return @mpoly A n -> @mpoly A n with
            | 0 => fun _ => 0
            | S n' => fun p => map (poly_pdiff d') p
            end
  end.

Lemma poly_pdiff0  n d : @poly_pdiff n d 0 = 0.
Proof.
  induction d;destruct n;simpl;try ring;auto.
Qed.

Lemma poly_pdiff1  n d : @poly_pdiff n d 1 == 0.
Proof.
  generalize dependent n.
  induction d;destruct n;simpl;try ring;try reflexivity;auto.
  intros m.
  destruct m.
  rewrite IHd;reflexivity.
  destruct m;reflexivity.
Qed.

Lemma poly_pdiff_const  n d x : @poly_pdiff n d (const_to_mpoly n x) == 0.
Proof.
  generalize dependent n.
  induction d;destruct n;simpl;try ring;try reflexivity;auto.
  intros m.
  destruct m.
  rewrite IHd;reflexivity.
  destruct m;reflexivity.
Qed.
#[global] Instance mpoly_pdiff_proper : forall n d, Proper (SetoidClass.equiv ==> SetoidClass.equiv)  (@poly_pdiff n d).
Proof.
  intros.
  intros a b H'.
  generalize dependent n.
  induction d;intros;destruct n;try (simpl;reflexivity).
  rewrite H';reflexivity.
  intros m.
  simpl.
  assert (m < length a \/ length a <= m)%nat by lia.
  assert (m < length b \/ length b <= m)%nat by lia.
  destruct H1, H2.
  - rewrite  (nth_indep _ _ (poly_pdiff d 0));auto.
    rewrite (nth_indep  (map (poly_pdiff d) b) _ (poly_pdiff d 0));auto.
    rewrite !map_nth.
    apply IHd.
    apply H'.
    rewrite length_map;auto.
    rewrite length_map;auto.
 - rewrite  (nth_indep _ _ (poly_pdiff d 0));auto.
   rewrite (nth_overflow (map (poly_pdiff d) b)).
   rewrite map_nth.
   assert (nth m a 0 == 0).
   {
     specialize (H' m).
     rewrite H'.
     rewrite nth_overflow;auto;reflexivity.
   }
   rewrite (IHd _ _ _ H3).
   rewrite poly_pdiff0;reflexivity.
   rewrite length_map;auto.
   rewrite length_map;auto.
 - rewrite nth_overflow.
   rewrite  (nth_indep _ _ (poly_pdiff d 0));auto;try (rewrite length_map;auto).
   rewrite map_nth.
   assert (nth m b 0 == 0).
   {
     specialize (H' m).
     rewrite <-H'.
     rewrite nth_overflow;auto;reflexivity.
   }
   rewrite (IHd _ _ _ H3).
   rewrite poly_pdiff0; reflexivity.
   rewrite length_map;auto.
 - rewrite !nth_overflow; try rewrite length_map; auto.
   reflexivity.
Defined.

Lemma poly_pdiff_plus m : forall (p : (mpoly m)) q n, poly_pdiff n (p + q) ==  poly_pdiff n p +  poly_pdiff n q.
Proof.
  induction m;intros; destruct n;try (simpl; rewrite add0;reflexivity).
  apply poly_sum_rule.
  intros n0.
  simpl.
  setoid_rewrite <- (poly_pdiff0 _ n) at 1.
  rewrite !map_nth.
  rewrite !sum_coefficient_nth.
  assert (forall r, nth n0 (map (@poly_pdiff m n) r) 0 = poly_pdiff n (nth n0 r 0)).
  {
    intros.
    replace 0 with (@poly_pdiff m n 0) by apply poly_pdiff0.
    rewrite map_nth.
    rewrite poly_pdiff0;auto.
  }
  simpl.
  rewrite !H1.
  apply IHm.
Qed.

Lemma poly_pdiff_mult m : forall (p : (mpoly m)) q n, poly_pdiff n (p * q) == q * poly_pdiff n p + p * poly_pdiff n q.
Proof.
  intros.
  generalize dependent m.
  induction n;intros.
  - destruct m.
    simpl.
    rewrite !mul0.
    rewrite add0.
    reflexivity.
    simpl poly_pdiff.
    rewrite addC.
    apply poly_product_rule.
 -  destruct m.
    simpl.
    rewrite !mul0.
    rewrite add0.
    reflexivity.
    simpl poly_pdiff.
    intros n0.
   setoid_rewrite <- (poly_pdiff0 _ n) at 1.
   simpl; rewrite !map_nth. 
  rewrite sum_coefficient_nth.
   rewrite !mult_polyf_convolution.
   revert n0.
   induction p;intros.
   + unfold convolution_coeff.
     simpl.
     rewrite !convolution_coeff_rec_nil.
     rewrite !convolution_coeff_rec_nil2.
     rewrite poly_pdiff0;rewrite add0;reflexivity.
   +  simpl.
     destruct n0.
    unfold convolution_coeff.
    simpl.
    rewrite add0.
    rewrite IHn.
    rewrite !add0.
    apply ring_eq_plus_eq;try reflexivity.
    rewrite ring_eq_mult_eq;try reflexivity.
    setoid_rewrite <- (poly_pdiff0 _ n) at 2.
    simpl; rewrite !map_nth. 
    reflexivity.
    rewrite !convolution_coeff_cons.
    rewrite poly_pdiff_plus.
    rewrite IHn.
    rewrite IHp.
    rewrite <-!addA.
    apply ring_eq_plus_eq; try reflexivity.
    rewrite (convolution_coeff_sym _ (poly_pdiff n a :: _)).
    rewrite convolution_coeff_cons.
    rewrite !addA.
    apply ring_eq_plus_eq.
    rewrite mulC;reflexivity.
    rewrite addC.
    apply ring_eq_plus_eq.
    rewrite convolution_coeff_sym; reflexivity.
    apply ring_eq_mult_eq; try reflexivity.
   setoid_rewrite <- (poly_pdiff0 _ n) at 2.
   rewrite map_nth.
   reflexivity.
Qed.

Lemma poly_pdiff_ntimes d n m (p : (mpoly d)): poly_pdiff n (ntimes m p) == ntimes m (poly_pdiff n p).
Proof.
 induction m.
 simpl.
 rewrite poly_pdiff0.
 reflexivity.
 simpl.
 rewrite poly_pdiff_plus.
 rewrite IHm.
 reflexivity.
Qed.

Lemma poly_pdiff_switch d : forall (p : (mpoly d)) m n, poly_pdiff n (poly_pdiff m p) == poly_pdiff m (poly_pdiff n p).
Proof.
  intros.
  generalize dependent d.
  generalize dependent n.
  induction m.
  - destruct d.
    simpl.
    rewrite poly_pdiff0; reflexivity.
    simpl.
    intros.
    apply nth_proper_list.
    induction n.
    + simpl.
      intros n1; rewrite !derive_poly_nth.
      reflexivity.
   + simpl.
     intros n1.
     setoid_rewrite <- (poly_pdiff0 _ n) at 1.
     rewrite !map_nth.
      rewrite !derive_poly_nth.
     setoid_rewrite <- (poly_pdiff0 _ n) at 2.
     rewrite map_nth.
      rewrite poly_pdiff_ntimes.
      reflexivity.
 - intros.
    destruct d.
    simpl.
     rewrite poly_pdiff0;reflexivity.
    simpl.
    intros n0.
    setoid_rewrite <- (poly_pdiff0 _ m) at 2.
   rewrite map_nth.
   destruct n.
   + simpl.
     rewrite !derive_poly_nth.
      setoid_rewrite <- (poly_pdiff0 _ m) at 1.
      rewrite map_nth.
      rewrite poly_pdiff_ntimes.
      reflexivity.
  +  simpl.
      setoid_rewrite <- (poly_pdiff0 _ n).
      rewrite !map_nth.
      rewrite <-IHm.
      apply mpoly_pdiff_proper.
      setoid_rewrite <- (poly_pdiff0 _ m) at 1.
      rewrite !map_nth.
      reflexivity.
Qed.

#[global] Instance mpoly_pdiffring n : PartialDifferentialRing (A := (mpoly n)).
Proof.
exists poly_pdiff.
- intros d; constructor.
  + apply mpoly_pdiff_proper.
  + intros; apply poly_pdiff_plus.
  + intros; rewrite poly_pdiff_mult; apply add_proper; [apply mulC|reflexivity].
  + apply poly_pdiff1.
- intros; apply poly_pdiff_switch.
Defined.

Lemma poly_comp_diff1 {m}  (i : nat) : i < m -> D[i] (poly_comp1 i : @mpoly A m) == 1.
Proof.
  simpl.
  revert m.
  induction i.
  - intros.
    destruct m; try lia.
    simpl.
    unfold derive_poly,derive_fast.
    simpl.
    intros n.
    destruct n;simpl.
    rewrite mul1.
    reflexivity.
    destruct n;simpl;reflexivity.
 - intros.
    destruct m; try lia.
    simpl.
    intros n.
    destruct n;simpl.
    rewrite IHi; try lia;reflexivity.
    destruct n; reflexivity.
Qed.

Lemma poly_comp_diff0 {m}  (i : nat) (j : nat) : (i <> j)%nat -> D[i] (poly_comp1 j : @mpoly A m) == 0.
Proof.
  simpl.
  intros.
  revert m.
  generalize dependent i.
  induction j.
  intros.
  destruct m.
  simpl.
  rewrite poly_pdiff0;reflexivity.
  intros n.
  simpl.
  destruct i; try lia.
  simpl.
  destruct n.
  rewrite poly_pdiff0.
  reflexivity.
  destruct n.
  rewrite poly_pdiff1;reflexivity.
  destruct n; reflexivity.
  intros.
  simpl.
  destruct m.
  rewrite poly_pdiff0;reflexivity.
  destruct i.
  simpl.
  intros n.
  reflexivity.
  simpl.
  intros n.
  destruct n;try reflexivity.
  rewrite IHj; try reflexivity; try lia.
  destruct n; reflexivity.
Qed.

Lemma mpoly_pdiff_comp_cons : forall {m n d} (x0 : mpoly m) (x : mpoly (S m)) y0 (y : @tuple m (mpoly (S n))), poly_pdiff d (mpoly_composition (x0 :: x : mpoly (S m)) (tuple_cons y0 y)) == poly_pdiff d (mpoly_composition x0 y) + mpoly_composition x (tuple_cons y0 y) * poly_pdiff d y0  + y0 * poly_pdiff d (mpoly_composition x (tuple_cons y0 y)).
Proof.
  intros.
  rewrite mpoly_composition_cons.
  rewrite poly_pdiff_plus.
  rewrite poly_pdiff_mult.
  rewrite !addA.
  reflexivity.
Qed.

Lemma mpoly_pdiff_comp_nil : forall {m n d} (y : @tuple m (mpoly (S n))), poly_pdiff d (mpoly_composition (0: mpoly m) y) == 0.
Proof.
  intros.
  unfold mpoly_composition.
  rewrite to_mmpoly_zero.
  rewrite zero_poly_eval.
  rewrite poly_pdiff0.
  reflexivity.
Qed.

Lemma mpoly_pdiff_chain0 : forall {n d} (x : mpoly 0) (y : @tuple 0 (mpoly (S n))), poly_pdiff d (mpoly_composition x y) == (sum (fun i => (poly_pdiff d (tuple_nth i y zero)) * mpoly_composition (poly_pdiff i x) y) 0).
Proof.
  intros.
  replace (mpoly_composition x y) with (const_to_mpoly (S n) x) by reflexivity.
  rewrite poly_pdiff_const.
  reflexivity.
Qed.

Lemma mpoly_pdiff_chain_nil : forall {m n d}  (y : @tuple (S m) (mpoly (S n))), poly_pdiff d (mpoly_composition 0 y) == (sum (fun i => (poly_pdiff d (tuple_nth i y 0)) * mpoly_composition (poly_pdiff i 0) y) (S m)).
Proof.
  intros.
  pose proof (mpoly_pdiff_comp_nil (d:=d) (n:=n) (m:=(S m)) y).
  simpl pdiff.
  rewrite H1.
  rewrite sum_zero; try reflexivity.
  intros.
  rewrite poly_pdiff0.
  rewrite composition_zero;try reflexivity.
  rewrite mul0;reflexivity.
Qed.

Lemma mpoly_pdiff_chain : forall {m n d} (x : mpoly m) (y : @tuple m (mpoly (S n))), poly_pdiff d (mpoly_composition x y) == (sum (fun i => (poly_pdiff d (tuple_nth i y zero)) * mpoly_composition (poly_pdiff i x) y) m).
Proof.
  simpl pdiff.
  induction m.
  intros;apply mpoly_pdiff_chain0.
  induction x.
  - intros.
    apply mpoly_pdiff_chain_nil.
 -  intros.
    destruct (destruct_tuple_cons y) as [y0 [yt ->]].
    pose proof ( mpoly_pdiff_comp_cons (d := d) (n:=n) (m:=m) a x y0 yt) as He.
    simpl pdiff.
    rewrite He.
    rewrite sum_S_fun.
    rewrite tuple_nth_cons_hd.
    setoid_rewrite derive_poly_cons1.
    setoid_rewrite poly_composition_plus_comp.
    rewrite distrL.
    rewrite addA, addC, !addA.
    apply ring_eq_plus_eq.
    rewrite mulC;apply ring_eq_mult_eq; try reflexivity.
    rewrite mpoly_comp_cons0.
    setoid_rewrite IHx.
    rewrite sum_S_fun.
    rewrite distrL.
    rewrite tuple_nth_cons_hd.
    rewrite !addA.
    apply ring_eq_plus_eq.
    rewrite !(mulC y0), !mulA; reflexivity.
    setoid_rewrite IHm.
    rewrite sum_mult.
    rewrite sum_plus.
    apply sum_ext.
    intros.
    rewrite tuple_nth_cons_tl.
    simpl poly_pdiff.
    rewrite mpoly_composition_cons.
    rewrite distrL.
    rewrite addC.
    apply ring_eq_plus_eq; try reflexivity.
    rewrite !(mulC y0), !mulA; reflexivity.
Qed.

End PartialDiffAlgebra.
