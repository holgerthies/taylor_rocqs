(*
   The semiring of natural numbers, and factorials

     factorial n, inv_factorial n == n! and 1 / n! in a semiring (with inverses of n +
         1)
     nth1 d i == the unit vector e_i in nat^d
     nat_semiring == the natural numbers as a semiring
*)
From Stdlib Require Import Psatz ZArith List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean.

Open Scope algebra_scope.

(* We define a ring structure on nat to work with multi-indices *)

#[global] Instance nat_setoid : Setoid nat.
Proof.
  exists (fun x y => (x=y)).
  constructor; intros a; intros;try auto.
  rewrite H, H0;auto.
Defined.

#[global] Instance nat_rawring : RawRing (A := nat).
Proof.
  constructor.
  apply 0%nat.
  apply 1%nat.
  intros a b.
  apply (a+b)%nat.
  intros a b.
  apply (a*b)%nat.
Defined.

#[global] Instance nat_semiring : SemiRing (A := nat).
Proof.
  constructor;intros;simpl;try lia;intros a b eq c d eq';lia.
Defined.

Notation "# n" := (embNat n) (at level 2) : algebra_scope.
#[global] Instance embNatNat : @EmbedNat nat _ _. 
Proof.
  exists (fun n => n);simpl;auto;lia.
Defined.

Section factorial.
Context `{SemiRing} `{@EmbedNat A _ _}.
Context `{Sn_invertible (A := A) (H := H) (R_rawRing := R_rawRing) (H0 := H0)}.
Definition inv_factorial  (n : nat) : A.
Proof.
  induction n.
  apply 1.
  apply  (inv_Sn n  * IHn).
Defined.

Definition factorial  (n : nat) : A.
Proof.
  induction n.
  apply 1.
  apply  (embNat (S n)  * IHn).
Defined.

End factorial.

Notation "![ n ]" := (inv_factorial n).
Notation "[ n ]!" := (factorial n).

Section factorialTheorems.
Context `{SemiRing} `{He : @EmbedNat A _ _}.
Context `{invSn : (Sn_invertible (A := A) (H:=_) (R_rawRing := _) (H0 := H0))}.
Add Ring TRing: (ComSemiRingTheory (A := A)). 

Lemma fact_invfact n : [n]! * ![n] == 1. 
Proof.
  induction n.
  simpl.
  ring.
  simpl.
  rewrite embNat_S.
  ring_simplify.
  rewrite mulC.
  rewrite (mulC (embNat  _)).
  rewrite <-!(mulA ![n]).
  rewrite (mulC ![n]).
  rewrite IHn.
  ring_simplify.
  rewrite mulA.
  rewrite IHn.
  ring_simplify.
  setoid_replace (embNat n * inv_Sn n + inv_Sn n ) with (ntimes (S n) 1 * inv_Sn n).
  rewrite inv_Sn_spec;reflexivity.
  rewrite <-ntimes_spec.
  rewrite mulC, <-ntimes_mult.
  setoid_rewrite mul1.
  simpl;ring.
Qed.

Lemma ntimes_invfact n x : ntimes (S n) (inv_factorial (S n) * x) == (inv_factorial n * x).
Proof.
  rewrite !ntimes_mult.
  setoid_replace x with (x*1) by ring.
  rewrite ntimes_mult.
  setoid_replace ( ![ S n] * (x * ntimes (S n) 1) ) with (![n] * ((ntimes (S n) 1) * (inv_Sn n)) * x) by (simpl;ring).
  rewrite inv_Sn_spec.
  ring.
Qed.

Lemma ntimes_embed n : #n == ntimes n 1.
Proof.
  rewrite ntimes_spec.
  ring.
Qed.

Lemma tuple_cons_plus {d} (n0 k0 : nat) (n k : nat^d ) : tuple_cons k0 k + tuple_cons n0 n == tuple_cons (k0+n0)%nat (k + n).
Proof.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  rewrite vec_plus_spec;auto.
  destruct i.
  rewrite !tuple_nth_cons_hd;reflexivity.
  rewrite !tuple_nth_cons_tl.
  rewrite vec_plus_spec; try lia;reflexivity.
Qed.

End factorialTheorems.

Section FactorialOrderTheorems.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring TRing: (ComRingTheory (A := A)). 
  

Lemma invfact_pos n : 0 <= ![n].
Proof.
  induction n.
  simpl.
  apply le_0_1.
  simpl.
  apply mul_pos_pos;try apply IHn.
  apply inv_Sn_pos.
Qed.
End FactorialOrderTheorems.

Section EmbedNat.

Context `{SemiRing} `{@EmbedNat A _ _}.

Context `{invSn : (Sn_invertible (A := A) (H:=_) (R_rawRing := _))}.

Add Ring TRing: (ComSemiRingTheory (A := A)). 
Lemma nat_plus_compat a b: #(a+b)%nat == #a + #b.
Proof.
  induction b.
  replace (a+0)%nat with a by lia.
  simpl.
  rewrite embNat0.
  ring.
  replace (a+S b)%nat  with (S (a+b)) by lia.
  simpl.
  rewrite !embNat_S.
  rewrite IHb.
  ring.
Qed.

Lemma nat_mult_compat a b: #(a*b)%nat == #a * #b.
Proof.
  induction b.
  replace (a*0)%nat with 0%nat by lia.
  simpl.
  rewrite embNat0.
  ring.
  replace (a*S b)%nat  with (a+a*b)%nat by lia.
  rewrite embNat_S.
  rewrite nat_plus_compat.
  rewrite IHb.
  simpl.
  ring.
Qed.

End EmbedNat.

Definition nth1 (d i : nat) : nat^d.
Proof.
  revert i.
  induction d;intros.
  apply 0.
  destruct i.
  apply (tuple_cons 1 0).
  apply (tuple_cons 0 (IHd i)).
Defined.
