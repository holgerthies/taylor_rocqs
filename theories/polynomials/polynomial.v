(*
   Univariate polynomials over a semiring

   Polynomials are lists of coefficients, lowest degree first. The operations only use the
   operations of RawRing.

   Definitions:
     poly == univariate polynomials (lists of coefficients)
     sum_polyf, mult_polyf == sum and product
     eval_poly a x == the value a(x)
     eval_poly_act act a x == Horner evaluation where x acts on the coefficients by act

   Instances:
     poly_SemiRing == polynomials as a semiring
*)
From Stdlib Require Import Psatz ZArith SetoidList List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra combinatorics.

Import ListNotations.
#[global] Instance list_A_setoid {A} {A_setoid : Setoid A} (d : A) : Setoid (list A).
Proof.
  exists (fun a b => forall n, nth n a d == nth n b d).
  split.
  intros a n; reflexivity.
  intros a b H0 n.
  rewrite H0.
  reflexivity.
  intros a b c H0 H1 n.
  rewrite H0, H1.
  reflexivity.
Defined.

Section RawPolynomial.
Context `{A_rawRing : RawRing}.

Definition poly := list A.

#[global] Instance poly_A_setoid  : (Setoid poly) := (list_A_setoid 0).

Fixpoint eval_poly_act {K : Type} (act : K -> A -> A) (a : poly) (x : K) : A :=
  match a with
  | nil => 0
  | h :: t => h + act x (eval_poly_act act t x)
  end.

End RawPolynomial.

(* Horner's scheme: eval_poly (a :: p) x = a + x * eval_poly p x *)
Abbreviation eval_poly := (eval_poly_act mul).

Section RawPolynomialOps.
Context `{A_rawRing : RawRing}.
Local Abbreviation poly := (@poly A).

Fixpoint sum_polyf (p1 p2 : poly) : poly :=
  match p1 with
  | nil => p2
  | a0 :: p1' => match p2 with
                 | nil => a0 :: p1'
                 | b0 :: p2' => (a0 + b0) :: sum_polyf p1' p2'
                 end
  end.

Fixpoint convolution_coeff_rec (a b : list A) n i :=
 nth (n-i)%nat a 0 * nth i b 0 + match i with
   | 0 => 0
   | S i' => convolution_coeff_rec a b n i'
  end.
Definition convolution_coeff (a b : list A) n := convolution_coeff_rec a b n n.
Fixpoint mult_coefficients_rec (a b : list A) n :=
 match n with
  | 0 => nil 
  | S n' =>  convolution_coeff a b ((length a + length b - 1) - n)%nat :: mult_coefficients_rec a b n'
   end.

Definition mult_coefficients a b := mult_coefficients_rec a b (length a + length b - 1).
Definition mult_polyf a b := match (a,b) with
                                    | (nil, _) =>nil 
                                    | (_, nil) =>nil 
                                    |  (_, _) => mult_coefficients a b end.
#[global] Instance poly_rawRing: RawRing (A := poly).
Proof.
  constructor.
  apply []. apply [1]. apply (sum_polyf). apply (mult_polyf).
Defined.
End RawPolynomialOps.

Section Polynomial.
Context `{A_semiRing : SemiRing}.

Add Ring ARing: ComSemiRingTheory.

Lemma sum_polyf_spec p1 p2 x: eval_poly (sum_polyf p1 p2) x == eval_poly p1 x + eval_poly p2 x.
Proof.
  revert p2.
  induction p1 as [| a0 p1'];intros; [simpl;ring|].
   destruct p2 as [| b0 p2'];[simpl;ring|].
   simpl.
   assert (forall y z u, y == z + u -> a0 + b0 + y == a0+z+(b0+u)) by (intros;rewrite H0;ring).
   apply H0.
   rewrite <-distrL.
   apply ring_eq_mult_eq;auto.
   ring.
Qed.
Lemma length_sum_coefficients a b : length (sum_polyf a b) = Nat.max (length a) (length b).
Proof.
 revert b.
 induction a;simpl;auto.
 intros.
 destruct b;simpl; auto.
Qed.

Lemma sum_coefficient_nth a b n : nth n (sum_polyf a b) 0 == nth n a 0 + nth n b 0.
Proof.
revert n b.
induction a;intros;simpl.
destruct n;auto;ring.
destruct b;destruct n;simpl; try ring;auto.
Qed.

Lemma convolution_coeff_rec_cons a b a0 n i  :(i <= n)%nat -> convolution_coeff_rec (a0 :: a) b (S n) i == convolution_coeff_rec a b n i.
Proof.
 intros.
 induction i.
 - simpl.
   rewrite Nat.sub_0_r;unfold nth;simpl.
   ring.
 - simpl.
   assert (i < n)%nat by lia.
   destruct (n-i)%nat eqn: E; [lia|].
   rewrite IHi; try lia.
   assert ((n - S i)%nat = n0) as -> by lia.
   ring.
Qed. 

Lemma convolution_coeff_cons a b a0 n : convolution_coeff (a0 :: a) b (S n) == a0 * nth (S n) b 0 + convolution_coeff a b n.
Proof.
 unfold convolution_coeff.
 simpl.
 destruct (n-n)%nat eqn:E;rewrite convolution_coeff_rec_cons;try lia;auto.
 ring.
Qed.
 

Definition mult_coefficients_rec_spec a b n m : (n < m)%nat -> nth n (mult_coefficients_rec a b m) 0 == convolution_coeff a b (length a + length b - 1  + n - m)%nat .
Proof.
 revert n.
 induction m; intros; try lia.
 destruct n; simpl;try rewrite Nat.add_0_r;auto;try ring.
 rewrite IHm;try lia.
 assert (length a + length b - 1 + S n - S m = length a + length b - 1 + n - m)%nat as -> by lia.
 auto;ring.
Qed.

Definition mult_coefficients_spec a b n : (n < length a + length b - 1)%nat -> nth n (mult_coefficients a b) 0 == convolution_coeff a b n.
Proof.
 intros.
 unfold mult_coefficients.
 rewrite mult_coefficients_rec_spec; auto.
 assert (length a + length b - 1 + n - (length a + length b - 1) = n)%nat as -> by lia.
 reflexivity.
Qed.

Lemma length_mult_coefficients a b : length (mult_coefficients a b) = (length a + length b - 1)%nat.
Proof.
 unfold mult_coefficients.
 induction (length a + length b - 1)%nat; simpl; try lia.
Qed.
Lemma convolution_coeff_rec_nil b i j : convolution_coeff_rec nil b j i == 0.
Proof.
 induction i;intros.
 simpl.
 destruct (j-0)%nat;ring.
 simpl.
 rewrite IHi.
 destruct (j - S i)%nat;ring.
Qed.    
Lemma convolution_coeff_rec_nil2 a i j : convolution_coeff_rec a [] j i == 0.
Proof.
 induction i;intros.
 simpl.
 destruct (j-0)%nat;ring.
 simpl.
 rewrite IHi.
 destruct (j - S i)%nat;ring.
Qed.    
Lemma mult_coefficients_single a0 b n : nth n (mult_coefficients (cons a0 nil) b) 0 == a0 * (nth n b 0).
Proof.
 destruct (Nat.le_gt_cases (n+1) ((length b))%nat).
 - rewrite mult_coefficients_spec; simpl;try rewrite Nat.sub_0_r;try lia.
   destruct n;unfold convolution_coeff;simpl.
   ring.
   rewrite Nat.sub_diag.
   rewrite convolution_coeff_rec_cons; try lia.
   rewrite convolution_coeff_rec_nil.
   ring.
 - assert (length (mult_coefficients (cons a0 nil) b) <= n)%nat.
  {
   rewrite length_mult_coefficients.
   simpl.
   lia.
  }
  rewrite !nth_overflow;try ring;try lia;auto.
Qed.
(* Lemma nth_ext_A_iff l1 l2 d1 d2 : (l1 == l2) <-> (length l1 = length l2 /\ forall n, n < length l1 -> nth n l1 d1 == nth n l2 d2). *)
(* Proof. *)
(*   intros. *)
(*   split;intros;[split|]. *)
(*   - apply (@eqlistA_length A SetoidClass.equiv);auto. *)
(*   - intros. *)
(*     generalize dependent n. *)
(*     induction H0. *)
(*     intros. *)
(*     simpl in H1;lia. *)
(*     destruct n. *)
(*     simpl;auto. *)
(*     intros. *)
(*     simpl. *)
(*     apply IHeqlistA. *)
(*     simpl in H2;lia. *)
(*  - destruct H0. *)
(*    generalize dependent l1. *)
(*    induction l2;intros. *)
(*    + simpl in H0. *)
(*      apply length_zero_iff_nil in H0. *)
(*      rewrite H0. *)
(*      reflexivity. *)
(*    + destruct l1. *)
(*      simpl in H0. *)
(*      lia. *)
(*      apply eqlistA_cons. *)
(*      specialize (H1 0%nat). *)
(*      simpl in H1. *)
(*      apply H1;lia. *)
(*      apply IHl2. *)
(*      simpl in H0;lia. *)
(*      intros. *)
(*      specialize (H1 (S n)). *)
(*      simpl in H1. *)
(*      apply H1. *)
(*      lia. *)
(*  Qed. *)

(* (* for compability with old version *) *)
Lemma nth_ext_A l1 l2 d1 d2 : length l1 = length l2 -> (forall n, n < length l1 -> nth n l1 d1 == nth n l2 d2) -> l1 == l2.
Proof.
 intros.
 intros n.
 assert (n < length l1 \/ length l1 <= n)%nat by lia.
 destruct H2.
 rewrite (nth_indep _ _ d1);auto.
 rewrite (nth_indep _ 0 d2);try lia.
 apply H1;auto.
 rewrite !nth_overflow;try lia;reflexivity.
Qed.

#[global] Instance nth_proper : forall n l, (Proper  (SetoidClass.equiv ==> SetoidClass.equiv) (fun (d :A) => nth n l d)).
Proof.
 intros.
 intros x y H0.
 destruct (Nat.lt_ge_cases n (length l) ).
 rewrite (nth_indep _ _ y);auto;reflexivity.
 rewrite !nth_overflow;auto.
Defined.

Lemma mult_coefficients_single_list a0 b : mult_coefficients (cons a0 nil) b == map (fun x => a0 * x) b.
Proof.

- intros n.
  rewrite mult_coefficients_single.

  assert (0 == ((fun x => a0 * x) 0)) as R by ring.
  pose proof (nth_proper n (map (fun x => a0 * x) b) _ _ R).
  simpl in H0.
  rewrite H0.
  rewrite map_nth.
  reflexivity.
Qed.

Lemma nil_eval a x : a == nil -> eval_poly a x == 0.
Proof.
 intros.
 induction a.
 simpl.
 reflexivity.
 simpl.
 setoid_replace a with 0.
 rewrite IHa.
 ring.
 intros n.
 specialize (H0 (S n)).
 simpl in H0.
 rewrite H0.
 destruct n;simpl;reflexivity.
 specialize (H0 0).
 simpl in H0.
 apply H0.
Qed.

Lemma eqlistA_destruct a0 a b0 b: a0 :: a == b0 :: b -> a0 == b0 /\ a == b.  
Proof.
 intros.
 pose proof (H0 0).
 simpl in H1.
 split;auto.
 intros n.
 specialize (H0 (S n)).
 simpl in H0;auto.
Qed.

#[global] Instance eval_proper : forall x, (Proper  (SetoidClass.equiv ==> SetoidClass.equiv) (fun l => eval_poly l x)).
Proof.
 intros.
 intros a b H0.
 generalize dependent a.
 induction b;intros.
 - rewrite nil_eval;auto.
   simpl;reflexivity.
 -  destruct a0.
    symmetry in H0.
    simpl.
    rewrite nil_eval.
    setoid_replace a with 0.
    ring.
    specialize (H0 0).
    simpl in H0;auto.
    intros n.
    specialize (H0 (S n)).
    simpl in H0;auto.
    rewrite H0.
    simpl;destruct n; reflexivity.
    simpl.
    destruct (eqlistA_destruct _ _ _ _ H0).
    rewrite IHb;auto.
    rewrite H1;ring.
Qed.
#[global] Instance eval_proper2 : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (eval_poly)).
Proof.
 intros.
 intros a b H0 c d H1.
 generalize dependent a.
 induction b;intros.
 - rewrite nil_eval;auto.
   simpl;reflexivity.
 -  destruct a0.
    symmetry in H0.
    rewrite nil_eval;auto; try reflexivity.
    rewrite nil_eval;auto;reflexivity.
    simpl.
    destruct (eqlistA_destruct _ _ _ _ H0).
    rewrite IHb;auto.
    rewrite H1.
    rewrite H2.
    ring.
Qed.
Lemma mult_coefficients_eval_single a0 b x : eval_poly (mult_coefficients (cons  a0 nil) b) x == a0 * eval_poly b x.
Proof.
 pose proof (eval_proper x). 
 rewrite H0;[|apply mult_coefficients_single_list].
 induction b;simpl;try ring.
 rewrite IHb.
 ring.
Qed.

Lemma mult_coefficients_nil b n : nth n (mult_coefficients nil b) 0 == 0.
Proof.
 destruct (Nat.le_gt_cases (n+1) ((length b-1))%nat).
 - rewrite mult_coefficients_spec; simpl; try lia.
   unfold convolution_coeff.
   apply convolution_coeff_rec_nil.
- rewrite nth_overflow;auto;try ring.
  rewrite length_mult_coefficients.
  simpl;lia.
Qed.

Lemma mult_coefficients_nil_equiv b : (mult_coefficients 0 b) == 0.
Proof.
 intros n0.
 rewrite mult_coefficients_nil.
 destruct n0; reflexivity.
Qed.
Lemma mult_coefficients_nil_list b : mult_coefficients nil b == repeat 0 (length b - 1)%nat.
Proof.
  intros n.
  rewrite mult_coefficients_nil, nth_repeat;auto;reflexivity.
Qed.

Lemma mult_coefficients_eval_nil b x : eval_poly (mult_coefficients nil b) x == 0.
Proof.
  pose proof (eval_proper x). 
  rewrite H0; try apply mult_coefficients_nil_list.
  induction (length b - 1)%nat;simpl;try reflexivity;auto.
  rewrite IHn.
  ring.
Qed.

Lemma convolution_coeff_zero a b n: (length a + length b - 1<= n)%nat  -> convolution_coeff a b n == 0.
Proof.
 revert n.
 induction a;intros.
 unfold convolution_coeff.
 rewrite convolution_coeff_rec_nil;auto;try ring.
 simpl in H0.
 destruct n; try ring.
 - assert (b = nil) as -> by (apply length_zero_iff_nil;lia).
   unfold convolution_coeff.
   simpl;ring.
 - rewrite convolution_coeff_cons.
   rewrite IHa; simpl in H0;try lia.
    rewrite nth_overflow; [ring | lia].
Qed.

Lemma convolution_coeff_rec_inv_S a b n i : (i < n)%nat -> convolution_coeff_rec a b n (n-i) == convolution_coeff_rec a b n (n - S i) + nth i a 0 * nth (n-i)%nat b 0.
Proof.
 simpl.
 destruct (n-i)%nat eqn:E.
 lia.
 intros.
 simpl.
 rewrite <-E.
 replace (n - (n-i))%nat with i by lia.
 destruct (n - S i)%nat eqn:E'.
 replace n0 with 0%nat by lia.
 simpl.
 ring.
 replace n0 with (S n1) by lia.
 ring.
Qed.

Lemma convolution_coeff_rec_opp a b n i: (i < n)%nat -> convolution_coeff_rec a b n n == convolution_coeff_rec a b n (n-S i)%nat + convolution_coeff_rec b a n i.
Proof.
 intros.
 induction i.
 - destruct n; try lia.
   simpl.
   rewrite Nat.sub_diag.
   rewrite Nat.sub_0_r.
   ring.
 - rewrite IHi; try lia.
   rewrite convolution_coeff_rec_inv_S.
   simpl.
   ring.
   lia.
Qed.
Lemma convolution_coeff_sym a b n : convolution_coeff a b n == convolution_coeff b a n.
Proof.
unfold convolution_coeff.
destruct n; [simpl; ring | ].
rewrite (convolution_coeff_rec_opp _ _ _ (n-1)%nat);try lia.
destruct n; [simpl;ring|].
replace (S (S n) - S (S n - 1))%nat with 1%nat by lia.
simpl.
rewrite Nat.sub_0_r, Nat.sub_diag.
ring_simplify.
destruct n.
ring.
replace (S n - n)%nat with 1%nat by lia.
ring.
Qed.

Lemma mult_coefficients_sym a b : mult_coefficients a b  == mult_coefficients b a.
Proof.
 apply (nth_ext_A _ _ 0 0).
 rewrite !length_mult_coefficients;lia.
 intros.
 rewrite length_mult_coefficients in H0.
 rewrite !mult_coefficients_spec; try lia.
 apply convolution_coeff_sym.
Qed.

Lemma mult_coefficients_nil_equiv2 b : (mult_coefficients b 0) == 0.
Proof.
 rewrite mult_coefficients_sym.
 apply mult_coefficients_nil_equiv.
Qed.
#[global] Instance nth_proper_list : forall n, (Proper  (SetoidClass.equiv ==> SetoidClass.equiv) (fun l => nth n l 0)).
Proof.
 intros.
 intros a b H0.
 apply H0.
Qed.
Lemma mult_coefficients_cons a b a0 b0 : mult_coefficients (a0 :: a) (b0 :: b) == sum_polyf (mult_coefficients [a0] (b0 :: b)) (0 :: mult_coefficients a (b0 :: b)).
Proof.
 apply (nth_ext_A _ _ 0 0).
 - rewrite length_sum_coefficients.
   rewrite !length_mult_coefficients;simpl.
   rewrite length_mult_coefficients;simpl.
   rewrite max_r;try lia.
 - intros.
   rewrite length_mult_coefficients in H0.
   simpl in H0.
   rewrite mult_coefficients_spec; try (simpl;lia).
   rewrite sum_coefficient_nth;try ring.
   rewrite nth_proper_list; try apply mult_coefficients_single_list.
   destruct n;simpl; [unfold convolution_coeff;simpl;ring|].
   rewrite convolution_coeff_cons.
   rewrite mult_coefficients_spec; try (simpl;lia).
   assert (0 == a0 * 0) as R by ring.
   rewrite (nth_proper n); try apply R.
   rewrite map_nth.
   simpl;reflexivity.
Qed.

Lemma mult_coefficients_eval_cons a b a0 x : eval_poly (mult_coefficients (a0 :: a) b) x == a0 * eval_poly b x + x*eval_poly (mult_coefficients a b) x.
Proof.
 rewrite <-mult_coefficients_eval_single.
 destruct b.
 - rewrite eval_proper; try apply mult_coefficients_sym.
   rewrite !mult_coefficients_eval_nil.
   rewrite eval_proper; try apply mult_coefficients_sym.
   rewrite !mult_coefficients_eval_nil.
   rewrite eval_proper; try apply mult_coefficients_sym.
   rewrite !mult_coefficients_eval_nil.
   ring.
 - rewrite eval_proper; try apply mult_coefficients_cons.
   rewrite sum_polyf_spec;simpl.
   ring.
Qed.

Lemma mult_coeff_spec a b x : eval_poly (mult_coefficients a b) x == eval_poly a x * eval_poly b x.
Proof.
 induction a; [rewrite mult_coefficients_eval_nil;simpl;ring |].
 simpl.
 rewrite mult_coefficients_eval_cons.
 rewrite IHa.
 ring.
Qed.

(* Definition derive_poly p := (proj1_sig  (poly_deriv_exists p)). *)

Lemma mult_coefficients0 a b : nth 0 (mult_coefficients a b) 0 == nth 0 a 0 * nth 0 b 0.
Proof.
  destruct a.
  rewrite mult_coefficients_nil.
  simpl;ring.
  simpl.
  rewrite nth_proper_list; try apply mult_coefficients_sym.
  destruct b;[rewrite mult_coefficients_nil;simpl;ring|].
  rewrite nth_proper_list; try apply mult_coefficients_cons.
  rewrite sum_coefficient_nth.
  rewrite nth_proper_list; try apply mult_coefficients_single_list.
  simpl;ring.
Qed.

Lemma mult_coefficient_cons' a0 a b : b <> nil -> mult_coefficients (a0 :: a) b == sum_polyf (mult_coefficients [a0] b) (0 :: (mult_coefficients a b)).
Proof.
  destruct b;intros;[contradict H0;auto |].
  apply mult_coefficients_cons.
Qed.

Lemma mult_polyf_spec a b x: eval_poly (mult_polyf a b) x == (eval_poly a x) * (eval_poly b x). 
Proof.
  destruct a; destruct b;try (simpl;ring).
  unfold mult_polyf.
  apply mult_coeff_spec.
Qed.
Lemma mult_poly_sym a b:  mult_polyf a b== mult_polyf b a.
Proof.
  destruct a;destruct b;unfold mult_polyf;intros n;destruct n;simpl;try reflexivity.
  apply mult_coefficients_sym.
  apply mult_coefficients_sym.
Qed.

Lemma mult_poly1 a :  mult_polyf a [1]==  a.
Proof.
  destruct a;unfold mult_polyf;auto;try reflexivity.
  apply (nth_ext_A _ _ 0 0);[rewrite length_mult_coefficients;simpl;lia|].
  intros.
  rewrite nth_proper_list; try apply mult_coefficients_sym.
  rewrite mult_coefficients_single.
  ring.
Qed.

Lemma mult_coefficients_convolution: forall (a b : list A) (n : nat), nth n (mult_coefficients a b) 0 == convolution_coeff a b n.
Proof.
  intros.
  destruct (Nat.lt_ge_cases n (length a + length b - 1)).
  apply mult_coefficients_spec;auto.
  rewrite convolution_coeff_zero; try lia.
  rewrite nth_overflow; [reflexivity |].
  rewrite length_mult_coefficients;lia.
Qed.

Lemma mult_coeffs_distr a b c : mult_coefficients a (sum_polyf b c) == sum_polyf (mult_coefficients a b) (mult_coefficients a c).

Proof.
  apply (nth_ext_A _ _ 0 0).
  rewrite length_mult_coefficients, !length_sum_coefficients, !length_mult_coefficients;lia.
  intros.
  rewrite sum_coefficient_nth.
  rewrite length_mult_coefficients, length_sum_coefficients in H0.
  rewrite !mult_coefficients_convolution.
  clear H0.
  revert n.
  induction a.
  intros.
  unfold convolution_coeff; rewrite !convolution_coeff_rec_nil;ring.
  destruct n.
  unfold convolution_coeff.
  simpl.
  rewrite sum_coefficient_nth.
  ring.
  rewrite !convolution_coeff_cons.
  rewrite IHa.
  rewrite sum_coefficient_nth.
  ring.
Qed.

Lemma mult_poly_distr a b c : mult_polyf a (sum_polyf b c) == sum_polyf (mult_polyf a b) (mult_polyf a c).
Proof.
  unfold mult_polyf.
  destruct a; destruct b; destruct c;  try (simpl;reflexivity);auto.
  simpl.
  apply (nth_ext_A _ _ 0 0).
  rewrite !length_mult_coefficients, length_sum_coefficients, length_mult_coefficients;simpl;lia.
  intros.
  rewrite sum_coefficient_nth.
  rewrite (nth_overflow nil); [ring |simpl;lia].
  apply mult_coeffs_distr.
Qed.

Lemma convolution_coeff_mult a b c n :  convolution_coeff (map (fun x : A => c * x) a) b n ==  c * convolution_coeff a b n.
Proof.
  revert a.
  induction n.
  - intros.
    unfold convolution_coeff.
    simpl.
    rewrite (nth_proper _ _ 0 (c*0)); try ring.
    rewrite map_nth.
    ring.
  - intros.
    destruct a.
    simpl.
    unfold convolution_coeff.
    rewrite convolution_coeff_rec_nil;ring.
    simpl.
    rewrite convolution_coeff_cons.
    rewrite IHn.
    rewrite convolution_coeff_cons.
    ring.
Qed.
Lemma mult_coefficients_nonempty l1 l2 a b : mult_coefficients (a :: l1) (b :: l2) <> [].
Proof.
  rewrite <- length_zero_iff_nil.
  rewrite length_mult_coefficients.
  simpl.
  lia.
Qed.

Lemma convolution_coeff_rec_equiv_nil a b i j : a == [] -> convolution_coeff_rec a b j i == 0.
Proof.
 intros.
 induction i;intros.
 simpl.
 replace (j-0)%nat with j by lia.
 rewrite (H0 j).
 destruct j; simpl;ring.
 simpl.
 rewrite IHi.
 rewrite (H0 (j - S i)%nat).
 destruct (j - S i)%nat;simpl;ring.
Qed.    

#[global] Instance convolution_coeff_proper : forall n, (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (fun a b => convolution_coeff a b n)).
Proof.
 intros n.
 induction n.
 - intros a b P x y H0.
   unfold convolution_coeff.
   simpl.
   ring_simplify.
   specialize (P 0).
   specialize (H0 0).
   rewrite P, H0.
   reflexivity.
 - intros a b P x y H0.
   destruct a; destruct b.
    unfold convolution_coeff;rewrite !convolution_coeff_rec_nil;reflexivity.
    unfold convolution_coeff;rewrite !convolution_coeff_rec_nil.
    rewrite convolution_coeff_rec_equiv_nil;try reflexivity;symmetry;auto.
    unfold convolution_coeff;rewrite !convolution_coeff_rec_nil.
    rewrite convolution_coeff_rec_equiv_nil;try reflexivity;auto.
    rewrite !convolution_coeff_cons.
    assert (a0 == b) by (intros m; specialize (P (S m)); simpl in P;auto).
    rewrite IHn;  try apply H0; try apply H1.
   rewrite nth_proper_list; try apply H0.
   specialize (P 0).
   simpl in P.
   rewrite P.
   reflexivity.
Qed.
Instance mult_coefficients_proper : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) mult_coefficients).
Proof.
 intros a b P x y H0.
 intros n.
 rewrite !mult_coefficients_convolution.
 apply convolution_coeff_proper;auto.
Qed.

Lemma mult_polyf_convolution a b n : nth n (mult_polyf a b) 0 == convolution_coeff a b n.
Proof.
  unfold mult_polyf.
  destruct a; destruct b; try (unfold convolution_coeff; try rewrite convolution_coeff_rec_nil;try rewrite convolution_coeff_rec_nil2;destruct n;simpl;ring).
  apply mult_coefficients_convolution.
Qed.

#[global] Instance mult_poly_proper : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) mult_polyf).
Proof.
 intros a b P x y H0.
 intros n.
 rewrite !mult_polyf_convolution.
 apply convolution_coeff_proper;auto.
Qed.

#[global] Instance sum_coefficients_proper : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) sum_polyf).
Proof.
 intros a b P x y H0.
 intros n.
 rewrite !sum_coefficient_nth.
 rewrite nth_proper_list;try apply P.
 rewrite (nth_proper_list _ _ _ H0).
 reflexivity.
Qed.

Lemma convolution_coeff_add a b c  n : convolution_coeff (sum_polyf a b) c n == convolution_coeff a c n + convolution_coeff b c n.
Proof.
  rewrite <-!mult_coefficients_convolution.
  rewrite nth_proper_list; try apply mult_coefficients_sym.
  rewrite nth_proper_list; try apply mult_coeffs_distr.
  rewrite sum_coefficient_nth.
  rewrite nth_proper_list; try apply (mult_coefficients_sym c);auto.
  rewrite (nth_proper_list n (mult_coefficients c b)); try apply (mult_coefficients_sym c);auto.
  ring.
Qed.

Lemma convolution_coeff_zero_list a n m : convolution_coeff (repeat 0 m) a n == 0. 
Proof.
  destruct m.
  - simpl.
    unfold convolution_coeff; rewrite convolution_coeff_rec_nil;ring.
  - simpl.
    revert m.
    induction n;intros.
    unfold convolution_coeff;simpl;ring.
    rewrite convolution_coeff_cons.
    destruct m.
    unfold convolution_coeff; rewrite convolution_coeff_rec_nil;ring.
    simpl;rewrite IHn;ring.
Qed.

Lemma mult_polyf_nil1 a : mult_polyf a [] = [].
Proof.
  simpl;unfold mult_polyf;destruct a;auto.
Qed.
Lemma mult_polyf_nil2 a : mult_polyf [] a = [].
Proof.
  simpl;unfold mult_polyf;destruct a;auto.
Qed.

Lemma mult_poly_assoc a b c:  mult_polyf (mult_polyf a b) c == mult_polyf a (mult_polyf b c).
Proof.
  apply (nth_ext_A _ _ 0 0).
  - destruct a;[rewrite !mult_polyf_nil2|destruct b; [rewrite mult_polyf_nil2, !mult_polyf_nil1|destruct c; [rewrite !mult_polyf_nil1|]]];simpl;auto.
    unfold mult_polyf.
    destruct (mult_coefficients (a :: a0) (a1 :: b)) eqn:E; [contradict E; apply mult_coefficients_nonempty|];rewrite <-E;clear E.
    destruct (mult_coefficients (a1 :: b) (a2 :: c)) eqn:E; [contradict E; apply mult_coefficients_nonempty|]; rewrite <-E; clear E.
    rewrite !length_mult_coefficients;simpl;lia.
  - intros.
    rewrite !mult_polyf_convolution.
    clear H0.
    destruct a.
    unfold mult_polyf at 1;unfold convolution_coeff; rewrite !convolution_coeff_rec_nil;ring.
    unfold mult_polyf.
    destruct b.
    unfold mult_polyf, convolution_coeff; rewrite convolution_coeff_rec_nil, convolution_coeff_rec_nil2;ring.
    destruct c.
    unfold convolution_coeff, mult_polyf; rewrite !convolution_coeff_rec_nil2;ring.
    revert a a0 a1 b a2 c.
    induction n;intros.
    + unfold convolution_coeff.
      simpl.
      rewrite !mult_coefficients0;simpl.
      ring.
    + rewrite convolution_coeff_proper; try apply mult_coefficient_cons'; try reflexivity; try discriminate.
      rewrite convolution_coeff_add.
      rewrite convolution_coeff_cons.
      ring_simplify.
      rewrite convolution_coeff_cons.
      rewrite mult_coefficients_convolution.
      rewrite convolution_coeff_proper; try apply mult_coefficients_single_list; try reflexivity.
      rewrite convolution_coeff_mult.
      destruct a0;[|rewrite IHn;ring].
      enough (convolution_coeff (mult_coefficients [] (a1 :: b)) (a2 :: c) n == convolution_coeff [] (mult_coefficients (a1 :: b) (a2 :: c)) n) as -> by ring.
     rewrite convolution_coeff_proper; try apply mult_coefficients_nil_list; try reflexivity.
     rewrite convolution_coeff_zero_list.
     unfold convolution_coeff; rewrite convolution_coeff_rec_nil;ring.
Qed.

#[global] Instance poly_SemiRing : SemiRing (A := poly).
Proof.

constructor;intros; try (simpl;apply (nth_ext_A _ _ 0 0);[intros;rewrite !length_sum_coefficients;simpl;lia|intros;rewrite !sum_coefficient_nth;destruct n; simpl;ring]); try (simpl;reflexivity).
   apply sum_coefficients_proper.
  apply mult_poly_proper.
  apply mult_poly_assoc.
  apply mult_poly_sym.
  unfold mult_polyf;destruct a;auto;try reflexivity.
  apply mult_poly1.
  apply mult_poly_distr.
Defined.

End Polynomial.

Section PolynomialSums.
Context `{R_semiRing : SemiRing }.

Add Ring RRing: ComSemiRingTheory.

#[global] Instance cons_proper : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (fun a0 a => a0 :: a)). 
Proof.
  intros a b H0 a0 b0 H1.
  intros n.
  destruct n.
  simpl;auto.
  simpl;auto.
Defined.

#[global] Instance sum_poly2_proper a : (Proper (SetoidClass.equiv ==> SetoidClass.equiv) (sum_polyf a)).
Proof.
  apply sum_coefficients_proper.
  reflexivity.
Defined.

#[global] Instance sum_poly1_proper a : (Proper (SetoidClass.equiv ==> SetoidClass.equiv) (fun b => sum_polyf b a)).
Proof.
  intros b b' H0.
  apply sum_coefficients_proper.
  apply H0.
  reflexivity.
Defined.

#[global] Instance mult_poly2_proper a : (Proper (SetoidClass.equiv ==> SetoidClass.equiv) (mult_polyf a)).
Proof.
  apply mult_poly_proper.
  reflexivity.
Defined.

#[global] Instance convolution_coeff_proper2 n a:  (Proper  (SetoidClass.equiv ==> SetoidClass.equiv) (fun b => convolution_coeff a b n)).
Proof.
 apply convolution_coeff_proper;reflexivity.
Defined.

#[global] Instance mult_coefficients2_proper a : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv) (mult_coefficients a)).
Proof.
 apply mult_coefficients_proper.
 reflexivity.
Defined.

Lemma mult_poly_cons a0 (a b : poly) : mult_polyf (a0 :: a) b == sum_polyf (mult_polyf [a0] b) (mult_polyf (0 :: a) b).

Proof.
  rewrite !(mult_poly_sym _ b).
  (* rewrite sum_coefficients_proper; try apply (mult_poly_sym _ b). *)
  rewrite <-mult_poly_distr.
  enough (sum_polyf [a0] (0 :: a) == a0 :: a) as ->;try reflexivity.
  apply (nth_ext_A _ _ 0 0).
  rewrite length_sum_coefficients;simpl;lia.
  intros.
  rewrite sum_coefficient_nth.
  destruct n; simpl;try ring.
  destruct n;ring.
Qed.

Lemma sum_poly0 a : sum_polyf a [] == a.
Proof.
  apply (nth_ext_A _ _ 0 0).
  rewrite length_sum_coefficients;simpl;lia.
  intros.
  
  rewrite sum_coefficient_nth.
  destruct n;simpl;ring.
Qed.

Lemma mult_polyf_shift_switch a0 a  b0 b : mult_polyf (0 :: (a0 :: a)) (b0 :: b) ==  mult_polyf (a0 :: a) (0 :: (b0 :: b)). 
Proof.
  apply (nth_ext_A _ _ 0 0).
  unfold mult_polyf; rewrite !length_mult_coefficients;simpl;lia.
  intros.
  rewrite !mult_polyf_convolution.
  destruct n.
  unfold convolution_coeff.
  simpl.
  ring.
  rewrite (convolution_coeff_sym  (a0 :: a)).
  rewrite !convolution_coeff_cons.
  rewrite convolution_coeff_sym;ring.
Qed.

Lemma sum_poly_assoc a b c : sum_polyf (sum_polyf a b) c == sum_polyf a (sum_polyf b c).
Proof.
  apply (nth_ext_A _ _ 0 0).
  rewrite !length_sum_coefficients;simpl;lia.
  intros.
  rewrite !sum_coefficient_nth;ring.
Qed.

Lemma sum_poly_sym a b : sum_polyf a b == sum_polyf b a.
Proof.
  apply (nth_ext_A _ _ 0 0).
  rewrite !length_sum_coefficients;simpl;lia.
  intros.
  rewrite !sum_coefficient_nth;ring.
Qed.

End PolynomialSums.
