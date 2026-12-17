(* rising factorials, used only by the legacy development *)
From Stdlib Require Import Psatz Setoid Classes.SetoidClass ZArith List.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
From TR Require Import algebra archimedean tuple combinatorics.
Open Scope algebra_scope.

Section risingFactorial.
Context `{SemiRing} `{@EmbedNat A _ _}.
Context `{Sn_invertible (A := A) (H := H) (R_rawRing := R_rawRing) (H0 := H0)}.
Definition rising_factorial  k n := factorial(k+n-1) * inv_factorial(k-1).
Definition rising_factorialt   {d} (k n : nat^d) : A.
Proof.
  induction d.
  apply 1.
  destruct (destruct_tuple_cons k) as [k0 [kt Pk]].
  destruct (destruct_tuple_cons n) as [n0 [nt P]].
  apply ((rising_factorial k0 n0) * (IHd kt nt)).
Defined.
End risingFactorial.

Notation "[ k ! n ]" := (rising_factorial k n).
Notation "t[ k ! n ]" := (rising_factorialt k n).

Section risingFactorialTheorems.
Context `{SemiRing} `{He : @EmbedNat A _ _}.
Context `{invSn : (Sn_invertible (A := A) (H:=_) (R_rawRing := _) (H0 := H0))}.
Add Ring TRing: (ComSemiRingTheory (A := A)).

#[global] Instance rising_factorial_proper {d}: Proper (equiv ==> equiv ==> equiv) (rising_factorialt (d:=d)).
Proof.
  intros a b eq e f eq'.
  induction d.
  simpl.
  reflexivity.
  simpl.
  destruct (destruct_tuple_cons a) as [k0 [kt ->]].
  destruct (destruct_tuple_cons e) as [n0 [nt ->]].
  destruct (destruct_tuple_cons b) as [k0' [kt' ->]].
  destruct (destruct_tuple_cons f) as [n0' [nt' ->]].
  apply (tuple_cons_equiv) in eq.
  apply (tuple_cons_equiv) in eq'.
  destruct eq.
  destruct eq'.
  rewrite H1.
  rewrite H3.
  rewrite (IHd _ _ H2 _ _ H4).
  reflexivity.
Defined.

Lemma rising_factorial1 n : [1 ! n]  == [n]!.
Proof.
 unfold rising_factorial.
 simpl.
 replace (n-0)%nat with n by lia.
 ring.
Qed.

Lemma rising_factorial0 n : [n ! 0]  == 1.
Proof.
 unfold rising_factorial.
 replace (n+0-1)%nat with (n-1)%nat by lia.
 rewrite fact_invfact.
 reflexivity.
Qed.

Lemma rising_factorialn1 k : [k+1 ! 1]  == #(k+1).
Proof.
 unfold rising_factorial.
 simpl.
 replace (k+1+1-1)%nat with (S k)%nat by lia.
 replace (k+1-1)%nat with k by lia.
 simpl.
 rewrite mulA.
 rewrite fact_invfact.
 replace (k+1)%nat with (S k) by lia.
 simpl;ring.
Qed.

Lemma rising_factorialt1 {d} (n : nat^d) : t[1 ! n]  == t[n]!.
Proof.
 intros.
 induction d.
 simpl.
 reflexivity.
 simpl.
 destruct (destruct_tuple_cons n) as [n0 [nt P]].
 destruct (destruct_tuple_cons 1) as [h1 [t1 P1]].
 setoid_rewrite vec1_cons in P1.
 apply tuple_cons_ext in P1.
 destruct P1 as [<- <-].
 rewrite rising_factorial1.
 rewrite IHd.
 reflexivity.
Defined.

Lemma rising_factorial_s n k : [k+1!n+1] == #(k+1) * [(k+2) ! n].
Proof.
  simpl.
  unfold rising_factorial.
  replace (k + 1 + (n+1) - 1)%nat with (S(k + n))%nat by lia.
  replace (k + 1 - 1)%nat with k by lia.
  replace (k + 2 + n- 1)%nat with (S (k + n))%nat by lia.
  replace (k + 2 - 1)%nat with (S k)%nat by lia.
  replace (k +1 )%nat with (S k)%nat by lia.
  enough (![k] == # (S k) * ![S k]) as -> by ring.
  simpl inv_factorial.
  rewrite <-mulA.
  setoid_replace (# (S k)) with (# (S k) * 1) by ring.
  rewrite <-ntimes_spec.
  rewrite inv_Sn_spec.
  ring.
Qed.

Lemma rising_factorial_s' n k : [k+2!n] == (inv_Sn k) * [(k+1) ! (n+1)].
Proof.
  simpl.
  unfold rising_factorial.
  replace (k + 1 + (n+1) - 1)%nat with (S(k + n))%nat by lia.
  replace (k + 1 - 1)%nat with k by lia.
  replace (k + 2 + n- 1)%nat with (S (k + n))%nat by lia.
  replace (k + 2 - 1)%nat with (S k)%nat by lia.
  simpl.
  ring.
Qed.

Lemma rising_factorial_ks n k : [k+2!n] ==   #(k+n+1) *  inv_Sn k * [(k+1) ! n].
Proof.
  simpl.
  unfold rising_factorial.
  replace (k + 1 + n - 1)%nat with (k + n)%nat by lia.
  replace (k + 1 - 1)%nat with k by lia.
  replace (k + 2 + n- 1)%nat with (S (k + n))%nat by lia.
  replace (k + 2 - 1)%nat with (S k)%nat by lia.
  replace (k + n + 1)%nat with (S (k + n))%nat by lia.
  simpl.
  ring.
Qed.

Lemma rising_factorial_sk n k : [k+1!n] ==   #(k+1) *  inv_Sn (k+n) * [(k+2) ! n].
Proof.
  simpl.
  unfold rising_factorial.
  replace (k + 1 + n - 1)%nat with (k + n)%nat by lia.
  replace (k + 1 - 1)%nat with k by lia.
  replace (k + 2 + n- 1)%nat with (S (k + n))%nat by lia.
  replace (k + 2 - 1)%nat with (S k)%nat by lia.
  replace (k + 1)%nat with (S k)%nat by lia.
  setoid_replace (#(S k) * inv_Sn (k + n) * ([S (k + n) ]! * ![ S k])) with ([k+n]!*![k] * (#(S (k+n))  * inv_Sn (k+n)) * (#(S k) * inv_Sn k)) by (simpl;ring).
  rewrite !ntimes_embed.
  rewrite !inv_Sn_spec;ring.
Qed.

Lemma rising_factorial_sn n k : [S k! S n] ==   #(k+n+1) * [S k ! n].
Proof.
  simpl.
  unfold rising_factorial.
  replace (S k + S n -1)%nat with (S (k + n))%nat by lia.
  replace (S k + n -1)%nat with (k + n )%nat by lia.
  replace (k+n+1)%nat with (S (k + n) )%nat by lia.
  simpl.
  ring.
Qed.

Lemma rising_factorialt_unfold {d} (n k : nat^d) : t[k+1!n] == t[k+n]! * t![k].
Proof.
  induction d.
  simpl;ring.
  rewrite vec1_cons.
  destruct (destruct_tuple_cons k) as [k0 [kt P]] eqn:E'.
  destruct (destruct_tuple_cons n) as [n0 [nt P']] eqn:E.
  rewrite P,P'.
  rewrite !tuple_cons_plus.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons (k0+1)%nat (kt+1))) as [h' [t' P1]].
  apply tuple_cons_ext in P1.
  destruct P1 as [<- <-].
  simpl.
  destruct (destruct_tuple_cons (tuple_cons (k0+n0)%nat (kt+nt))) as [h'' [t'' P1']].
  apply tuple_cons_ext in P1'.
  destruct P1' as [<- <-].
  rewrite <-P', <-P.
  rewrite E,E'.
  rewrite IHd.
  unfold rising_factorial.
  replace (k0 + 1 -1)%nat with k0 by lia.
  replace (k0 + 1 + n0  -1)%nat with (k0 + n0)%nat by lia.
  ring.
Qed.
End risingFactorialTheorems.
