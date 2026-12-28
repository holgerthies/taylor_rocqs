(*
   Polynomials in several variables over a semiring

   A polynomial in d + 1 variables is a polynomial with polynomials in d variables as
   coefficients. The operations only use the operations of RawRing.

   Definitions:
     A{x^d}, mpoly d == polynomials in d variables over A
     p.[y] == the value of p at the tuple y (eval_tuple)
     p.{x} == p with the first variable set to x (eval_mpoly)
     const_to_mpoly d a == the constant polynomial a
     poly_comp1 i == the variable x_i
     mpoly_composition p qs == p with q_i substituted for x_i
     shift_mpoly p y0 == the polynomials x |-> p(x + y0)

   Instances:
     mpoly_SemiRing == polynomials in d variables as a semiring

   Main results:
     mpoly_add_spec, mpoly_mul_spec, mpoly_composition_spec : evaluation commutes with
         sums, products and composition
*)
From Stdlib Require Import Psatz ZArith SetoidList List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra polynomial.

Import ListNotations.

Section MultiRawPoly.
Context `{R_rawRing : RawRing  }.
Fixpoint mpoly n :=
  match n with
  | 0 => A
  | (S n) => @poly (mpoly n)
  end.

Lemma mpoly_setoid_rawring n : {H : Setoid (mpoly n) & RawRing (A := mpoly n)}.
Proof.
  induction n.
  exists H.
  apply R_rawRing.
  exists (poly_A_setoid (H := (projT1 IHn)) (A_rawRing := (projT2 IHn))).
  apply poly_rawRing.
Defined.

#[global] Instance mpoly_setoid n : Setoid (mpoly n) := (projT1 (mpoly_setoid_rawring n)).
#[global] Instance mpoly_rawRing n: RawRing (A := (mpoly n)) := (projT2 (mpoly_setoid_rawring n)).
Fixpoint const_to_mpoly n x : (mpoly n) := 
  match n with
  | 0 => x
  | (S n) => [const_to_mpoly n x]
 end.
Definition eval_mpoly {n} (p : mpoly (S n)) x := eval_poly p (const_to_mpoly n x).
End MultiRawPoly.
Section MultiPolySemiRing.
Context `{R_semiRing : SemiRing }.
Lemma mpoly_semiring n :  SemiRing (A := mpoly n).
Proof.
  induction n.
  apply R_semiRing.
  apply (poly_SemiRing (A_semiRing := IHn)).
Defined.

#[global] Instance mpoly_SemiRing n:  SemiRing (A := (mpoly n)) := mpoly_semiring n.
End MultiPolySemiRing.

Notation "p .{ x }" := (eval_mpoly  p x) (at level 1, left associativity).

(* p(x_1, ..., x_n): substitute x_1 for the outer variable, then the others *)
Fixpoint eval_tuple {R} `{R_rawRing : RawRing (A:=R)} {n} : @mpoly R n -> @tuple n R -> R :=
  match n return @mpoly R n -> @tuple n R -> R with
  | 0 => fun p _ => p
  | S n' => fun p t => let (hd, T) := destruct_tuple_cons t in let (tl, _) := T in eval_tuple (p.{hd}) tl
  end.

#[global] Instance pmeval_proper {R} `{R_semiRing : SemiRing (A:=R)} n t : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv) (fun p => eval_tuple (n := n) p t)).
Proof.
  intros a b H0.
  induction n; simpl;auto.
  destruct (destruct_tuple_cons t) as [x0 [tl P]].
  apply IHn.
  apply eval_proper;auto.
Defined.

#[global] Instance const_to_mpoly_proper {R} `{R_semiRing : SemiRing (A:=R)}  n : (Proper  (SetoidClass.equiv ==>  SetoidClass.equiv) (const_to_mpoly n)).
Proof.
  intros a b eq.
  induction n;simpl;auto.
  intros n0.
  destruct n0;auto.
  destruct n0;auto;reflexivity.
Qed.
#[global] Instance pmeval_proper2 {R} `{R_semiRing : SemiRing (A:=R)}  n : (Proper  (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (eval_tuple (n := n))).
Proof.
  intros a b H0 c d H1.
  generalize dependent c.
  generalize dependent d.
  induction n;intros.
  simpl;auto.
  simpl.
  (* destruct (destruct_tuple c) as [c0 [ctl Pc]]. *)
  (* destruct (destruct_tuple d) as [d0 [dtl Pd]]. *)
  destruct (destruct_tuple_cons c) as [ch [t0 ->]].
  destruct (destruct_tuple_cons d) as [dh [t1 ->]].
  (* rewrite <-proj1_sig_tuple_cons in Pc. *)
  (* rewrite <-proj1_sig_tuple_cons in Pd. *)
  (* apply Subset.subset_eq in Pc. *)
  (* apply Subset.subset_eq in Pd. *)
   apply tuple_cons_equiv in H1.
  (* apply tuple_cons_ext in Pd. *)
  (* destruct Pc as [eq1 ->]. *)
  (* destruct Pd as [eq2 ->]. *)
  (* apply tuple_cons_equiv in H1. *)
  enough (a.{ch} == b.{dh}).
  apply IHn;auto.
  apply H1.
  unfold eval_mpoly.
  apply eval_proper2;auto.
  (* rewrite <-eq1, <-eq2. *)
  apply const_to_mpoly_proper;auto.
  apply H1.
Qed.

Lemma const_to_mpoly_spec {R} `{R_semiRing : SemiRing (A:=R)}  n p x0 : (eval_poly p (const_to_mpoly n x0)) == p.{x0}.
Proof.
  induction n;simpl;reflexivity.
Defined.

Lemma mpoly_add_spec {R} `{R_semiRing : SemiRing (A:=R)}  {n} (p1 p2 : (@mpoly R n)) x : eval_tuple (p1 + p2) x == eval_tuple p1 x +eval_tuple p2 x.
Proof.
  revert x.
  induction n;intros;simpl; try ring; try reflexivity.
  destruct (destruct_tuple_cons x) as [x0 [tl P]].
  unfold eval_mpoly at 1.
  rewrite pmeval_proper; try apply sum_polyf_spec.
  rewrite IHn.
  simpl.
  apply add_proper;rewrite pmeval_proper;try apply const_to_mpoly_spec;reflexivity.
Qed.

Lemma mpoly_mul_spec {R} `{R_semiRing : SemiRing (A:=R)}  {n} (p1 p2 : (@mpoly R n)) x : eval_tuple (p1 * p2) x == eval_tuple p1 x * eval_tuple p2 x.
Proof.
  revert x.
  induction n;intros;simpl; try ring; try reflexivity.
  destruct (destruct_tuple_cons x) as [x0 [tl P]].
  rewrite pmeval_proper; try apply mult_polyf_spec.
  rewrite IHn.
  simpl.
  apply mul_proper;rewrite pmeval_proper;try apply const_to_mpoly_spec;reflexivity.
Qed.

Lemma zero_poly_eval {R} `{R_rawRing : RawRing (A:=R)}  {n} (x : @tuple n R)  : eval_tuple 0 x = 0.
Proof.
  revert x.
  induction n;intros;simpl; try ring;try reflexivity.
  destruct (destruct_tuple_cons x) as [x0 [tl P]].
  rewrite IHn;reflexivity.
Qed.

Lemma const_to_mpoly_eval  {R} `{R_semiRing : SemiRing (A:=R)}  (n :nat) (a : R) x : eval_tuple (const_to_mpoly n a) x == a.
Proof.
  revert a x.
  induction n;intros;simpl;try reflexivity.
  destruct (destruct_tuple_cons x) as [x0 [tl P]].
  unfold eval_mpoly.
  simpl.
  rewrite mpoly_add_spec.
  rewrite mpoly_mul_spec.
  rewrite !IHn.
  setoid_rewrite zero_poly_eval.
  rewrite mul0.
  rewrite add0.
  reflexivity.
Qed.

Lemma eval_tuple_cons_simpl {R} `{R_rawRing : RawRing (A:=R)} {m}  (p : @mpoly R (S m)) hd (tl : R^m) : eval_tuple (p : mpoly (S m)) (tuple_cons hd tl) = eval_tuple (eval_mpoly p hd) tl.
Proof.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons hd tl)) as [h0 [t0 P0]]. 
  apply tuple_cons_ext in P0.
  destruct P0 as [-> ->]. 
  reflexivity.
Qed.
Lemma eval_tuple_cons {R} `{R_semiRing : SemiRing (A:=R)} {m} (p0 : @mpoly R m) (p : @mpoly R (S m)) hd (tl : R^m) : eval_tuple ((p0 :: p) : mpoly (S m)) (tuple_cons hd tl) == eval_tuple p0 tl + hd * (eval_tuple p (tuple_cons hd tl)).
Proof.
  simpl.
   destruct (destruct_tuple_cons (tuple_cons hd tl)) as [h0 [t0 P0]]. 
  apply tuple_cons_ext in P0.
  destruct P0.
  replace t0 with tl by auto.
  unfold eval_mpoly.
  simpl.

  rewrite mpoly_add_spec.

  apply ring_eq_plus_eq; try reflexivity.
  rewrite mpoly_mul_spec.
  apply ring_eq_mult_eq;try reflexivity.
  rewrite const_to_mpoly_eval.
  rewrite H0.
  reflexivity.
Qed.
Notation "p .[ x ]" := (eval_tuple  p x) (at level 1, left associativity).

Section MultiPolyComposition.
Context `{R_semiRing : SemiRing }.
Definition to_mmpoly {n} m (p : @mpoly A n) : (@mpoly (@mpoly A m ) n).
Proof.
  induction n.
  apply (const_to_mpoly m p).
  simpl in p.
  induction p.
  apply [].
  apply ((IHn a) :: IHp).
Defined.

Definition mpoly_composition {n m} (p : @mpoly A n) (qs : @tuple n (@mpoly A m)) : (@mpoly A m).
Proof.
  pose proof (to_mmpoly m p).
  apply (eval_tuple (n:=n) X qs).
Defined.

Definition eval_tuple_rec {n m} (ps : @tuple n (@mpoly A m)) (xs : @tuple m A) : @tuple n A.
Proof.
  induction n.
  exists [];simpl;reflexivity.
  destruct (destruct_tuple_cons ps) as [hd [tl P]].
  specialize (IHn tl).
  apply (tuple_cons (eval_tuple hd xs) IHn).
Defined.

Add Ring RRing: ComSemiRingTheory.

Lemma const_to_mpoly_zero n : (const_to_mpoly n 0) == 0.
Proof.
  induction n.
  simpl.
  reflexivity.
  simpl const_to_mpoly.
  intros k.
  destruct k.
  simpl.
  apply IHn.
  simpl.
  destruct k; reflexivity.
Qed.

Lemma const_to_mpoly_one n : (const_to_mpoly n 1) == 1.
Proof.
  induction n.
  simpl.
  reflexivity.
  simpl const_to_mpoly.
  intros k.
  destruct k.
  simpl.
  apply IHn.
  simpl.
  destruct k; reflexivity.
Qed.
Lemma const_to_mpoly_zero_equiv {m} n (a : mpoly m) : a == 0 -> (const_to_mpoly n a) == 0.
Proof.
  revert a.
  induction n;intros.
  simpl.
  apply H0.
  simpl const_to_mpoly.
  intros k.
  destruct k.
  simpl.
  apply IHn.
  apply H0.
  simpl.
  destruct k; reflexivity.
Qed.

Lemma const_to_mpoly_plus n p1 p2 : (const_to_mpoly n (p1 + p2)) == const_to_mpoly n p1 + const_to_mpoly n p2.
Proof.
  induction n.
  simpl.
  reflexivity.
  simpl const_to_mpoly.
  intros k.
  destruct k.
  simpl.
  apply IHn.
  simpl.
  destruct k; reflexivity.
Qed.
Lemma const_to_mpoly_mult n p1 p2 : (const_to_mpoly n (p1 * p2)) == const_to_mpoly n p1 * const_to_mpoly n p2.
Proof.
  induction n.
  simpl.
  reflexivity.
  simpl const_to_mpoly.
  intros k.
  destruct k.
  simpl.
  unfold convolution_coeff.
  simpl.
  rewrite add0.
  apply IHn.
  simpl.
  destruct k; reflexivity.
Qed.
Lemma to_mmpoly_cons {n} m (p0 : mpoly n) (p : @mpoly A (S n)) : (to_mmpoly m ((p0 :: p) : @mpoly A (S n))) = (to_mmpoly m p0) :: (to_mmpoly m p).
Proof.
  simpl to_mmpoly.
  reflexivity.
Qed.

Lemma to_mmpoly_zero {n} m : (to_mmpoly m (0 : (@mpoly A n)))  == 0.
Proof.
  simpl to_mmpoly.
  induction n.
  simpl.
  apply const_to_mpoly_zero.
  intros k.
  destruct k;simpl;reflexivity.
Qed.

Lemma to_mmpoly_one {n} m : (to_mmpoly m (1 : (@mpoly A n)))  == 1.
Proof.
  simpl to_mmpoly.
  induction n.
  simpl.
  apply const_to_mpoly_one.
  intros k.
  destruct k;simpl.
  apply IHn.
  destruct k;reflexivity.
Qed.
Lemma to_mmpoly_zero_equiv {n} m (a : mpoly n) : a == 0 -> (to_mmpoly m a)  == 0.
Proof.
  intros.
  induction n.
  simpl.
  pose proof (const_to_mpoly_zero_equiv m a).
  rewrite H1; try reflexivity;auto.
  induction a.
  rewrite to_mmpoly_zero.
  reflexivity.
  rewrite to_mmpoly_cons.
  intros k.
  destruct k.
  simpl.
  apply IHn.
  specialize (H0 0).
  simpl in H0.
  apply H0.
Opaque to_mmpoly.
  simpl.
Transparent to_mmpoly.
  assert (a0 == 0).
  intros k0.
  specialize (H0 (S k0)).
  simpl in H0.
  rewrite H0.
  destruct k0; reflexivity.
  specialize (IHa H1).
  specialize (IHa k).
  rewrite IHa.
  destruct k; reflexivity.
Qed.

#[global] Instance to_mmpoly_proper {n} m : Proper (SetoidClass.equiv ==> SetoidClass.equiv) (to_mmpoly (n := n) m).
Proof.
  induction n.
  intros a b eq.
  simpl.
  rewrite eq.
  reflexivity.
  intros a.
  induction a;intros b eq.
  rewrite to_mmpoly_zero.
  rewrite to_mmpoly_zero_equiv; try reflexivity.
  rewrite eq; reflexivity.
  rewrite to_mmpoly_cons.
  destruct b.
  + rewrite to_mmpoly_zero.
    intros k.
    destruct k.
    simpl.
    rewrite to_mmpoly_zero_equiv;try reflexivity.
    specialize (eq 0).
    simpl in eq.
    apply eq.
Opaque to_mmpoly. simpl. Transparent to_mmpoly.
    assert (a0 == 0).
    {
      intros j.
      specialize (eq (S j)).
      simpl in eq.
      rewrite eq.
      destruct j;reflexivity.
    }
    pose proof (to_mmpoly_zero_equiv m (a0 : (mpoly (S n))) H0 k).
    rewrite H1. 
    destruct k;reflexivity.
 + rewrite to_mmpoly_cons.
   intros k.
   destruct k.
   simpl.
   apply IHn.
   specialize (eq 0).
   simpl in eq.
   apply eq.
Opaque to_mmpoly. simpl. Transparent to_mmpoly.
    assert (a0 == b).
    {
       intros j.
       specialize (eq (S j)).
       simpl in eq.
       apply eq.
    }
    specialize (IHa b H0 k ).
    apply IHa.
Qed.

Lemma mpoly_composition_cons {n m}  (p0 : @mpoly A n) (p : @mpoly A (S n)) (q0 : @mpoly A m) (qs : @tuple n (@mpoly A m)) : mpoly_composition (p0 :: p : (@mpoly A (S n))) (tuple_cons q0 qs) == mpoly_composition p0 qs + q0 * mpoly_composition p (tuple_cons q0 qs).
Proof.
  unfold mpoly_composition.
  rewrite to_mmpoly_cons.
  rewrite eval_tuple_cons.
  reflexivity.
Qed.

Definition eval_tuple_rec_cons {n m} p0 (ps : @tuple n (@mpoly A m)) (xs : @tuple m A) : eval_tuple_rec (tuple_cons p0 ps) xs = tuple_cons (eval_tuple p0 xs) (eval_tuple_rec ps xs).
Proof.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons p0 ps)) as [hd [tl P]].
  apply tuple_cons_ext in P.
  destruct P as [-> ->].
  reflexivity.
Qed.

Lemma mpoly_composition_spec {n m} (p : @mpoly A n) (qs : @tuple n (@mpoly A m)) xs : eval_tuple (mpoly_composition p qs) xs == eval_tuple p (eval_tuple_rec qs xs). 
Proof.
induction n.
- simpl.
  simpl in p.
  unfold mpoly_composition, to_mmpoly.
  simpl.
  rewrite const_to_mpoly_eval;ring.
-  destruct (destruct_tuple_cons qs) as [q0 [qt ->]].
   induction p.
   + unfold mpoly_composition.
     rewrite to_mmpoly_zero.
     rewrite !zero_poly_eval.
     setoid_rewrite zero_poly_eval.
     simpl.
     reflexivity.
   +  rewrite mpoly_composition_cons.
      rewrite mpoly_add_spec.
      rewrite eval_tuple_rec_cons.
      rewrite eval_tuple_cons.
      apply ring_eq_plus_eq.
      apply IHn.
      rewrite mpoly_mul_spec.
      apply ring_eq_mult_eq;try reflexivity.
      rewrite IHp.
      rewrite eval_tuple_rec_cons.
      reflexivity.
Qed.

End MultiPolyComposition.

Section Composition.

Context `{SemiRing}.
Add Ring ARing: ComSemiRingTheory.

Definition poly_comp1 {m} (n : nat) : @mpoly A m .
Proof.
  revert m.
  induction n;intros.
  destruct m.
  apply 0.
  apply [0;1].
  destruct m.
  apply 0.
  apply [IHn m].
Defined.

#[global] Instance mpoly_composition_proper {n m}: (Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (mpoly_composition (n := n) (m := m))).
Proof.
  intros a b eq c d eq'.
  unfold mpoly_composition.
  rewrite eq'.
  apply pmeval_proper.
  rewrite eq.
  reflexivity.
Defined.

Lemma poly_comp1_composition {m n} (f : @tuple n (mpoly (S m))) (i : nat) : mpoly_composition (poly_comp1 i) f == tuple_nth i f 0.
Proof.
  generalize dependent m.
  generalize dependent n.
  induction i;intros.
  - destruct n.
    simpl mpoly_composition.
    setoid_rewrite to_mmpoly_zero_equiv; try reflexivity.
    intros n0.
    rewrite tuple_nth_nil.
    reflexivity.
    simpl poly_comp1.
    destruct (destruct_tuple_cons f) as [f0 [t ->]].
    rewrite tuple_nth_cons_hd.
    rewrite mpoly_composition_cons.
    unfold mpoly_composition.
    rewrite to_mmpoly_zero.
    rewrite zero_poly_eval.
    rewrite addC,add0.
    setoid_replace ([1 : mpoly n]) with (1 : mpoly (S n)) by reflexivity.
    pose proof (to_mmpoly_one (n:=(S n)) (S m)).
    rewrite H1.
    rewrite <-const_to_mpoly_one.
    rewrite const_to_mpoly_eval.
    rewrite mul1; reflexivity.
 - destruct n.
    simpl mpoly_composition.
    setoid_rewrite to_mmpoly_zero_equiv; try reflexivity.
    intros n0.
    rewrite tuple_nth_nil.
    reflexivity.
    simpl mpoly_composition.
    
    destruct (destruct_tuple_cons f) as [f0 [t ->]].
    rewrite tuple_nth_cons_tl.
    rewrite mpoly_composition_cons.
    rewrite IHi.
    unfold mpoly_composition.
    setoid_rewrite to_mmpoly_zero_equiv; try reflexivity.
    rewrite zero_poly_eval.
    rewrite mul0, add0.
    reflexivity.
Qed.

Lemma poly_composition_plus_comp : forall {m n} x y (z :@tuple m (mpoly (S n))) , mpoly_composition (x+y) z == (mpoly_composition x z) + (mpoly_composition y z).
Proof.
  intros.
  induction m.
  - simpl.
    intros [].
    apply const_to_mpoly_plus.
    destruct n0;reflexivity.
 - destruct (destruct_tuple_cons z) as [z0 [t ->]].
   generalize dependent x.
   induction y;intros.
   rewrite add0.
   unfold mpoly_composition at 3.
   rewrite to_mmpoly_zero.
   rewrite zero_poly_eval.
   rewrite add0.
   reflexivity.
   destruct x.
   rewrite addC.
   rewrite add0.
   unfold mpoly_composition at 2.
   rewrite to_mmpoly_zero.
   rewrite zero_poly_eval.
   rewrite addC, add0.
   reflexivity.
   simpl mpoly_composition.
   rewrite !mpoly_composition_cons.
   rewrite IHm.
   rewrite !addA.
   apply ring_eq_plus_eq; try reflexivity.
   rewrite (addC _ (_ + _)).
   rewrite !addA.
   apply ring_eq_plus_eq; try reflexivity.
   rewrite <-distrL.
   apply ring_eq_mult_eq; try reflexivity.
   specialize (IHy x).
   rewrite IHy.
   rewrite addC.
   reflexivity.
Qed.

Lemma nth_S {T : Type} n a0 (a : list T)  : nth (S n) (cons a0 a) = nth n a.
Proof.
  simpl;reflexivity.
Qed.

Lemma mult_poly_shift  {n} (x y : mpoly (S n)) : (0 :: x) * y  == 0 :: (x * y).
Proof.
  revert x.
  destruct y;intros.
  rewrite !mul0.
  intros [];simpl; try destruct n0; try reflexivity.
  rewrite mulC.
  simpl (_ * _).
  unfold mult_polyf at 1.
  rewrite mult_coefficients_cons.
  rewrite mult_coefficients_single_list.
  rewrite map_cons.
  rewrite <-mult_coefficients_single_list.
  simpl sum_polyf.
  rewrite mul0, add0.
  destruct x.
   setoid_replace ([0 : mpoly n] ) with (0 : mpoly (S n)) by  (intros [];simpl;try destruct n0;try reflexivity).
  rewrite !mult_coefficients_nil_equiv2.
  simpl.
  intros []; try destruct n0; try reflexivity.
  rewrite mult_poly_sym.
  rewrite mult_poly_cons.
  intros n0.
  destruct n0; try reflexivity.
  rewrite !nth_S.
  apply nth_proper_list.
  apply sum_poly2_proper.
  rewrite mult_coefficients_sym.
  destruct y.
  setoid_replace ([0 : mpoly n] ) with (0 : mpoly (S n)) by  (intros [];simpl;try destruct n1;try reflexivity).
  simpl mult_polyf.
  rewrite mult_polyf_nil2.
  rewrite !mult_coefficients_nil_equiv2;reflexivity.
  rewrite mult_polyf_shift_switch.
  rewrite mult_poly_sym.
  reflexivity.
Qed.

Lemma poly_composition_mult_comp : forall {m n} x y (z :@tuple m (mpoly (S n))) , mpoly_composition (x*y) z == (mpoly_composition x z) * (mpoly_composition y z).
Proof.
  intros.
  induction m.
  - simpl.
    intros []; try destruct n0;try reflexivity.
    unfold convolution_coeff.
    simpl.
    rewrite add0.
    simpl.
    apply const_to_mpoly_mult.
 - destruct (destruct_tuple_cons z) as [z0 [t ->]].
   generalize dependent y.
   induction x;intros.
   +  setoid_rewrite mult_polyf_nil2.
      unfold mpoly_composition; rewrite !to_mmpoly_zero; rewrite !zero_poly_eval; rewrite mulC,mul0.
      reflexivity.
   + setoid_rewrite mult_poly_cons.
     setoid_rewrite poly_composition_plus_comp.
     rewrite !mpoly_composition_cons.
     rewrite mulC.
     rewrite distrL.
     apply ring_eq_plus_eq.
     * induction y.
       rewrite mult_polyf_nil1.
      unfold mpoly_composition; rewrite !to_mmpoly_zero; rewrite !zero_poly_eval; rewrite mulC,mul0;reflexivity.
      unfold mult_polyf.
      rewrite mult_coefficients_single_list.
      rewrite map_cons.
      rewrite !(mpoly_composition_cons).
      rewrite <-mult_coefficients_single_list.
      rewrite !IHm.
      rewrite (mulC _ (mpoly_composition a t)), distrL.
      apply ring_eq_plus_eq;try reflexivity.
      rewrite <-mulA, (mulC _ z0).
      rewrite mulA.
      apply ring_eq_mult_eq;try reflexivity.
      destruct y.
      rewrite mult_coefficients_nil_equiv2.
      unfold mpoly_composition; rewrite !to_mmpoly_zero; rewrite !zero_poly_eval, mul0;reflexivity.
      rewrite IHy.
      rewrite mulC;reflexivity.
     * setoid_rewrite mult_poly_shift.
      rewrite mpoly_composition_cons.
      unfold mpoly_composition at 1; setoid_rewrite to_mmpoly_zero; rewrite !zero_poly_eval, addC,add0.
      rewrite IHx.
      rewrite <-mulA.
      rewrite (mulC z0).
      rewrite mulC.
      reflexivity.
Qed.

Lemma poly_id_spec {m} hd (tl : A^m) :   ([0; 1] : mpoly (S m)) .[ tuple_cons hd tl] == hd. 
  simpl.
  destruct (destruct_tuple_cons (tuple_cons hd tl)) as [h0 [t0 P0]].
  unfold eval_mpoly.
  simpl.
  rewrite mul0,add0,mul1,addC,add0.
  rewrite const_to_mpoly_eval.
  apply tuple_cons_ext in P0.
  destruct P0.
  rewrite H1;reflexivity.
Qed.

Lemma eval_tuple_emb {m} (p : mpoly m) hd (tl : A^m) : eval_tuple ([p] : mpoly (S m)) (tuple_cons hd tl) == eval_tuple p tl.
Proof.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons hd tl)) as [h0 [t0 P0]].
  setoid_replace t0 with tl.
  simpl.
  setoid_replace (p + const_to_mpoly m h0 * 0) with p.
  reflexivity.
  rewrite mul0.
  rewrite add0;reflexivity.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  destruct t0; destruct tl.
  simpl in *.
  injection P0.
  intros -> _.
  reflexivity.
Qed.

Lemma poly_comp1_eval {m} :forall x n,  (@poly_comp1 m n) .[ x] == tuple_nth n x 0.
Proof.
  intros.
  generalize dependent m.
  induction n;intros.
  - simpl;destruct m.
    simpl.
    rewrite tuple_nth_nil;reflexivity.
    destruct (destruct_tuple_cons x) as [hd [tl P]].
    rewrite P.
    rewrite poly_id_spec.
    rewrite tuple_nth_cons_hd;reflexivity.
  - simpl;destruct m.
    simpl.
    rewrite tuple_nth_nil;reflexivity.
    destruct (destruct_tuple_cons x) as [hd [tl ->]].
    rewrite eval_tuple_emb.
    rewrite tuple_nth_cons_tl.
    apply IHn.
Qed.

Lemma composition_zero :forall {m n} (x : mpoly m) (y : @tuple m (mpoly (S n))) , x == 0 -> mpoly_composition x y == 0.
Proof.
  intros.
  unfold mpoly_composition.
  rewrite to_mmpoly_zero_equiv; auto.
  rewrite zero_poly_eval; reflexivity.
Qed.

Lemma mpoly_comp_cons0 : forall {m n} (x : mpoly (S m)) y0 (y : @tuple m (mpoly (S n))), mpoly_composition (0:: x : mpoly (S m)) (tuple_cons y0 y) == y0 * (mpoly_composition x (tuple_cons y0 y)).
Proof.
  intros.
  rewrite mpoly_composition_cons.
  rewrite composition_zero; try reflexivity.
Qed.

Definition shift_mpoly {d e} (p : (@mpoly A (S d))^e ) (y0 : A^(S d)) : (@mpoly A (S d))^e.
Proof.
 destruct (seq_to_tuple (def := 0) (fun i => (poly_comp1  (m:=(S d)) i) + (const_to_mpoly (S d) y0\_i)) (S d)). 
 apply (tuple_map (fun p => mpoly_composition p x) p).
Defined.

End Composition.
Notation "A {x ^ d }" := (@mpoly A d) (at level 1).
