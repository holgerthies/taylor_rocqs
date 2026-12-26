(*
   Semirings, rings and differential semirings

   The operations are separated from the laws, so that algorithms can also run on types
   without the laws, such as balls.

   Structures:
     RawRing, RawRingWithOpp == types with 0, 1, +, * (and -), without laws
     SemiRing, Ring == commutative semirings and rings over a setoid
     Derivation D == D is a derivation of a semiring
     PartialDifferentialRing == a semiring with commuting derivations pdiff i
     Sn_invertible == a semiring in which every n + 1 has an inverse inv_Sn n

   Definitions:
     sum f n == f 0 + ... + f (n - 1)
     npow x n, ntimes n x == the power x^n and the multiple n x
     embNat n == the natural number n in the semiring (EmbedNat)
     D[i] f == the i-th partial derivative pdiff i f
     Dx[k] f == the iterated partial derivative of f for a tuple k of orders

   Instances:
     VectorSemiRing, VectorRing, VectorPDiffRing == tuples A^d with componentwise
         operations
*)
From Stdlib Require Import Psatz List ZArith SetoidList Classical.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple.
Import ListNotations.
Declare Scope algebra_scope.
Delimit Scope algebra_scope with alg.
Open Scope algebra_scope.
Declare Scope fun_scope.

Class RawRing  {A : Type} `{Setoid A}:= {
      zero : A;
      one : A;
      add : A -> A -> A;
      mul : A -> A -> A;
 }.
Class RawRingWithOpp `{R_rawRing :RawRing} :={
    opp : A ->A
  } .
Class EmbedNat   `{R_rawRing : RawRing} := {
  embNat     : nat -> A ;
  embNat0     : embNat 0 == zero ;
  embNat_S     : forall n, embNat (S n) == add (embNat n) one ;
 }.

Definition sum `{A_Rawring : RawRing } (f : nat -> A) n := (fold_right add zero (map f (seq 0 n))).

Fixpoint npow `{A_Rawring : RawRing } (x : A) (n : nat) : A :=
    match n with
    | O => one 
    | S m => mul x (npow x m)
    end.
Infix "+" := add : algebra_scope.
Infix "*" := mul : algebra_scope.
Notation "1" := one : algebra_scope.
Notation "0" := zero : algebra_scope.

Notation "x \_ i" := (tuple_nth i x 0) (at level 2).
 
Class SemiRing `{R_rawRing : RawRing}   := {

      add_proper :: Proper (equiv ==> equiv ==> equiv) add;
      mul_proper :: Proper (equiv ==> equiv ==> equiv) mul;
      addA : forall a b c, add (add a b) c == add a (add b c);
      addC : forall a b, add a b == add b a;
      add0 : forall a, add a zero == a; 
      mulA: forall a b c, mul (mul a b) c == mul a (mul b c);
      mulC : forall a b, mul a b == mul b a;
      mul0 : forall a, mul a zero == zero; 
      mul1 : forall a, mul a one == a; 
      distrL : forall a b c, mul a (add b c) == add (mul a b) (mul a c)
    }.

Lemma ComSemiRingTheory `{A_comSemiRing : SemiRing } : semi_ring_theory 0 1 add mul equiv.
Proof.
  constructor.
  intro; rewrite addC; apply add0.
  exact addC.
  symmetry; apply addA.
  intro; rewrite mulC; apply mul1.
  intros;rewrite mulC;apply mul0.
  exact mulC.
  symmetry ; apply mulA.
  intros m n p.
  rewrite mulC.
  rewrite (mulC n p).
  rewrite (mulC m p).
  apply distrL.
Qed.

Class Ring `{Ropp : RawRingWithOpp} `{R_semiRing : @SemiRing A _ _} := {
    opp_proper :: Proper (equiv ==> equiv) opp;
    addI : forall a, add a (opp a) == zero;
}.

Definition minus  `{RawRingWithOpp} (x y : A)  := add x (opp y).

#[global] Instance minus_proper `{Ring} : Proper (equiv ==> equiv ==> equiv) minus.
Proof.
  intros a b P0 c d P1.
  unfold minus.
  rewrite P0,P1;reflexivity.
Defined.

Notation "- x" := (opp x) : algebra_scope.
Infix "-" := minus : algebra_scope.

(* Class Field `{A_Ring : Ring} := { *)
(*       inv : forall {x}, (not (x == zero)) -> A; *)
(*       mulI : forall x (p : (not (x == zero))), mul (inv p) x == one; *)
(*       distinct_0_1 : (not (zero == one)) *)
(*     }. *)

Lemma sum_S_fun `{RawRing} (f : nat -> A) n : (sum f ( S n)) == f 0%nat + (sum (fun n => (f (S n))) n).
Proof.
  unfold sum.
  simpl.
  enough (map f (seq 1 n) = map (fun n => f (S n)) (seq 0 n)) as -> by reflexivity.
  rewrite <- seq_shift.
  rewrite map_map;auto.
Qed.

Section Sums.
Context `{SemiRing}.
Add Ring ARing : ComSemiRingTheory.

Lemma sum_1 (f : nat -> A) : (sum f 1) == (f 0%nat). 
Proof.
  unfold sum;simpl;auto.
  ring_simplify.
  reflexivity.
Qed.
Lemma sum_S (f : nat -> A) n : (sum f (S n)) == add (sum f n) (f n). 
Proof.
  revert f.
  induction n;intros.
  unfold sum; simpl;ring.
  rewrite sum_S_fun.
  rewrite IHn.
  ring_simplify.
  rewrite <- sum_S_fun.
  ring.
Qed.

Lemma sum_ext f g d  : (forall n, (n < d)%nat -> (f n) == (g n)) -> sum f d == sum g d.
Proof.
  intros.
  induction d;intros.
  unfold sum; simpl; reflexivity.
  rewrite !sum_S.
  rewrite IHd;[| intros; apply H1;  lia].
  rewrite H1;try lia;reflexivity.
Qed.

Lemma ring_eq_plus_eq : forall x y x' y', x == x' -> y == y' -> x + y == x' + y'.
Proof.
  intros x y _ _ <- <-;ring.
Qed.

(* Lemma double_sum_S_inner' f f' g m k :  sum (fun i => (sum (fun j => f j * f i * g i) (S m))) k ==  sum (fun i => (sum (fun j => f j * f i * g i) m)) k + sum (fun i => f m * f i * g i) k. *)
(* Proof. *)
(*   induction k. *)
(*   unfold sum;simpl;ring. *)
(*   rewrite !sum_S. *)
(*   rewrite !IHk. *)
(*   ring. *)
(* Qed. *)

Lemma sum_backwards f n : sum f n == sum (fun j => f (n-(S j))%nat) n.
Proof.
  induction n.
  unfold sum;simpl.
  reflexivity.
  rewrite sum_S.
  rewrite sum_S_fun.
  replace (S n - 1)%nat with n by lia.
  rewrite addC.
  apply add_proper; try reflexivity.
  rewrite IHn.
  apply sum_ext.
  intros.
  replace (S n - ((S (S n0))))%nat with (n - S n0)%nat by lia.
  reflexivity.
Qed.

Lemma sum_zero (f : nat -> A) d : (forall i, i < d  -> f i == 0) -> (sum f d) == 0. 
Proof.
  intros.
  induction d.
  unfold sum;reflexivity.
  rewrite sum_S.
  rewrite IHd;auto.
  rewrite H1;auto.
  ring.
Qed.

Lemma sum_mult (f : nat -> A) (x : A) d : x * (sum f d) ==  (sum (fun n=> x * f n) d).
Proof.
  induction d.
  unfold sum;simpl.
  ring.
  rewrite !sum_S.
  ring_simplify.
  rewrite IHd.
  ring.
Qed.
Lemma sum_plus (f : nat -> A) (g : nat -> A) d : (sum f d) + (sum g d) ==  (sum (fun n=> f n + g n) d).
Proof.
  induction d.
  unfold sum;simpl.
  ring.
  rewrite !sum_S.
  rewrite addA.
  rewrite (addC (f d)).
  rewrite <-!addA.
  rewrite IHd.
  ring.
Qed.
Lemma sum_single (f : nat -> A) j d : (j < d) -> (forall i, i < d -> (not (i = j)) -> f i == 0) -> (sum f d) == f j. 
Proof.
  intros.
  induction d; try lia.
  rewrite sum_S.
  assert (j < d \/ j = d)%nat by lia.
  destruct H3.
  rewrite IHd;auto.
  enough (f d == 0) as -> by ring.
  apply H2;lia.
  rewrite H3.
  rewrite sum_zero;[ring|].
  intros.
  apply H2;lia.
Qed.

Lemma sum_fin (f : nat -> A) m : (forall i, i >= m  -> f i == 0) -> forall d, (m <= d) -> (sum f d) == (sum f m). 
Proof.
  intros.
  induction d.
  assert (m = 0)%nat as -> by lia; reflexivity.
  assert (m <= d \/ m = S d) as [Hd| ->] by lia;rewrite !sum_S.
  rewrite IHd;auto.
  rewrite H1; try lia;ring;auto.
  reflexivity.
Qed.

End Sums.

Class Derivation `{R_semiRing : SemiRing} (D : A -> A) := {
    derivation_proper :: Proper (equiv ==> equiv) D;
    derivation_add : forall a b, D (add a b) == add (D a) (D b);
    derivation_mul : forall a b, D (mul a b) == add (mul (D a) b) (mul a (D b));
    derivation_one : D one == zero
}.

Section DerivationTheory.
Context {R : Type} `{R_semiRing : SemiRing (A := R)}.
Add Ring RRing : (ComSemiRingTheory (A := R)).
Context (D : R -> R) `{D_derivation : !Derivation D}.

Lemma derivation_zero : D 0 == 0.
Proof.
  setoid_replace (0 : R) with (0 * 0 : R) at 1 by ring.
  rewrite derivation_mul; ring.
Qed.

#[global] Instance iter_proper n : Proper (equiv ==> equiv) (Nat.iter n D).
Proof.
  induction n; intros p q Hpq; [exact Hpq|].
  simpl; apply derivation_proper; apply IHn; exact Hpq.
Qed.

Lemma iter_add n p q : Nat.iter n D (p + q) == Nat.iter n D p + Nat.iter n D q.
Proof. induction n; [reflexivity|]; simpl; rewrite IHn; apply derivation_add. Qed.

Lemma iter_zero n : Nat.iter n D 0 == 0.
Proof. induction n; [reflexivity|]; simpl; rewrite IHn; apply derivation_zero. Qed.
End DerivationTheory.

Class PartialDifferentialRing  `{R_semiRing : SemiRing}:= {
    pdiff : nat -> A -> A;
    pdiff_derivation :: forall n, Derivation (pdiff n);
    pdiff_comm : forall d1 d2 r, pdiff d1 (pdiff d2 r) == pdiff d2 (pdiff d1 r)
}.

Section PartialDifferentialRingTheory.
Context `{PartialDifferentialRing}.
Add Ring PDRing : ComSemiRingTheory.

#[global] Instance pdiff_proper n : Proper (equiv ==> equiv) (pdiff n).
Proof. apply derivation_proper. Defined.

Lemma pdiff_plus d r1 r2 : pdiff d (add r1 r2) == add (pdiff d r1) (pdiff d r2).
Proof. apply derivation_add. Qed.

Lemma pdiff_mult d r1 r2 : pdiff d (mul r1 r2) == add (mul r2 (pdiff d r1)) (mul r1 (pdiff d r2)).
Proof. rewrite derivation_mul; ring. Qed.

Lemma pdiff_one d : pdiff d one == zero.
Proof. apply derivation_one. Qed.
End PartialDifferentialRingTheory.

Definition nth_derivative  `{PartialDifferentialRing }  (i : nat) (y : A) (n : nat) :  A.
Proof.
  induction n.
  apply y.
  apply (pdiff i IHn).
Defined.

Lemma nth_derivative_S `{PartialDifferentialRing } i (f : A) n : (nth_derivative i f (S n)) == (nth_derivative i (pdiff i f) n).
Proof.
  induction n.
  simpl;reflexivity.
  simpl.
  rewrite IHn;reflexivity.
Qed.

#[global] Instance nth_derivative_proper `{PartialDifferentialRing } i n : Proper (equiv ==> equiv) (fun f => nth_derivative i f n ).
Proof.
  intros a b eq.
  induction n.
  simpl;rewrite eq;reflexivity.
  simpl.
  rewrite IHn.
  reflexivity.
Defined.

Lemma nth_derivative_plus `{PartialDifferentialRing } (f g : A) i n:  (nth_derivative i (f + g) n) == (nth_derivative i f n) + (nth_derivative i g n).
Proof.
  intros.
  induction n.
  simpl;reflexivity.
  simpl.
  rewrite IHn.
  rewrite pdiff_plus.
  reflexivity.
Qed.

Definition derive_rec_helper  `{PartialDifferentialRing } {d} (i : nat) (y : A) (n : nat^d) : A.
Proof.
  revert i.
  induction d;intros.
  apply y.
  destruct (destruct_tuple_cons n) as [hd [tl P]].
  apply (nth_derivative i (IHd tl (S i)) hd).
Defined.

Definition derive_rec_helper_next  `{PartialDifferentialRing } {d} (i : nat) (y : A) n0 (n : nat^d) : derive_rec_helper i y (tuple_cons n0 n) = nth_derivative i (derive_rec_helper (S i) y n) n0.
Proof.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons n0 n)) as [hd [tl p]].
  apply tuple_cons_ext in p.
  destruct p as [-> ->].
  reflexivity.
Qed.
Definition derive_rec `{PartialDifferentialRing } {d}  (y : A) (n : nat^d) := derive_rec_helper 0 y n.
#[global] Instance derive_helper_proper `{PartialDifferentialRing } {d} (i : nat^d) j : Proper (equiv ==> equiv) (fun f => derive_rec_helper j f i ).
Proof.
  intros a b eq.
  revert j.
  induction d;intros;simpl.
  rewrite eq;reflexivity.
  destruct (destruct_tuple_cons i) as [hd [tl P]].
  apply nth_derivative_proper.
  setoid_rewrite IHd.
  reflexivity.
Defined.

#[global] Instance derive_rec_proper `{PartialDifferentialRing } {d} (i : nat^d) : Proper (equiv ==> equiv) (fun f => derive_rec f i ).
Proof.
  unfold derive_rec.
  apply derive_helper_proper.
Defined.
Lemma derive_rec_helper_plus  `{PartialDifferentialRing }  {m} (k : nat^m) a b i :  derive_rec_helper i (a+b) k == derive_rec_helper i a k + derive_rec_helper i b k.
Proof.
  revert i.
  induction m;intros;simpl;try reflexivity.
   destruct (destruct_tuple_cons k) as [hd [tl P]].
   rewrite <-nth_derivative_plus.
   apply nth_derivative_proper.
   rewrite IHm.
   reflexivity.
Qed.

Lemma derive_rec_plus  `{PartialDifferentialRing }  {m} (k : nat^m) a b  :  derive_rec  (a+b) k == derive_rec  a k + derive_rec b k.
Proof.  apply derive_rec_helper_plus.  Qed.

Lemma nth_deriv_independent `{PartialDifferentialRing }   f i j n : nth_derivative i (pdiff j f) n  == pdiff j (nth_derivative i f n).
Proof.
  induction n.
  simpl.
  intros;reflexivity.
  simpl.
  intros.
  rewrite IHn.
  pose proof (pdiff_comm  i j (nth_derivative i f n)).
  apply H1.
Qed.

Lemma deriv_next_helper `{PartialDifferentialRing }  {m} f  i j (k : nat^m)  : derive_rec_helper i (pdiff j f) k == pdiff j (derive_rec_helper i f k).
Proof.
  revert f i.
  induction m;intros.
  simpl.
  intros;reflexivity.
  simpl.
  destruct (destruct_tuple_cons k) as [hd [tl P]].
  specialize (IHm tl f (S i)).
  rewrite nth_derivative_proper; try apply IHm.
  rewrite nth_deriv_independent.
  reflexivity.
Qed.

Lemma deriv_rec_next `{PartialDifferentialRing }  {m} f  hd (tl : nat^m) : (derive_rec (pdiff 0 f) (tuple_cons hd tl)) == (derive_rec f (tuple_cons (S hd) tl)).
Proof.
Opaque SetoidClass.equiv.
    unfold derive_rec;simpl.
    destruct (destruct_tuple_cons (tuple_cons hd tl)) as [hd' [tl' P]].
    destruct (destruct_tuple_cons (tuple_cons (S hd) tl)) as [hd'' [tl'' P']].
    apply tuple_cons_ext in P.
    apply tuple_cons_ext in P'.
    destruct P as [<- <-].
    destruct P' as [<- <-].
    rewrite nth_derivative_proper; try apply deriv_next_helper.
    rewrite nth_derivative_S.
    reflexivity.
Transparent SetoidClass.equiv.
Qed.

Notation "D[ i ] f" := (pdiff i f) (at level 4) : algebra_scope.
Notation "Dx[ x ] f" := (derive_rec f x) (at level 4) : algebra_scope.
(* Notation "D[ i ]n f" := (nth_derivative i f n) (at level 4) : algebra_scope. *)

(* Class TotalOrder {A} `{Setoid A}:= { *)
(*       le : A -> A -> Prop; *)
(*       le_proper :: Proper (equiv ==> equiv ==> equiv) le; *)
(*       le_refl : forall x, le x x; *)
(*       le_anti_sym : forall x y, le x y -> le y x -> x == y; *)
(*       le_trans : forall x y z, le x y -> le y z -> le x z; *)
(*       le_total : forall x y, le x y \/ le y x *)
(*  }. *)

(*    Infix "<=" := le. *)

(*   Class TotallyOrderedField `{R_Field :Field} `{R_TotalOrder : TotalOrder (A := A) (H:=H)} := { *)
(*       le_plus_compat : forall x y z, le x y -> le (add x z) (add y z); *)
(*       mul_pos_pos : forall x y, le zero x -> le zero y -> le zero (mul x y) *)
(*     }. *)

(* Section Norm. *)
(*   Context `{A: Type} `{B : Type}. *)
(*   Context `{semiRingA : SemiRing A}. *)
(*   Context `{TotallyOrderedFieldB : TotallyOrderedField B}. *)
(*   Class NormedSemiRing := { *)
(*     norm : A -> B ; *)
(*     norm_proper :: Proper (SetoidClass.equiv ==> SetoidClass.equiv) norm; *)
(*     norm_nonneg : forall x, 0 <= norm x; *)
(*     norm_zero : forall x,  norm x == 0 <-> x == 0; *)
(*     norm_triangle : forall x y, norm (x+y) <= norm x + norm y; *)
(*     norm_mult : forall x y, norm (x*y) <= norm x * norm y; *)
(*   }. *)

(* End Norm. *)

(* Notation "|| x ||" := (norm x) (at level 2). *)

Section RingTheory.
Context `{A_Ring : Ring }.
Add Ring ARing : ComSemiRingTheory.
Fixpoint ntimes (n : nat) x := 
 match n with
  | 0 => 0
  | (S n') => x + ntimes n' x
 end. 
Lemma ntimes_zero n : ntimes n 0 == 0.
Proof.
 induction n;simpl;auto;try ring.
 rewrite IHn; ring.
Qed.
Lemma ntimes_plus n x y : ntimes n (x+y) == ntimes n x + ntimes n y.
Proof.
  induction n;simpl;[ring|].
  rewrite IHn;ring.
Qed.

Lemma ntimes_mult n x y : ntimes n (x*y) == x * ntimes n y.
Proof.
  induction n;simpl;[ring|].
  rewrite IHn;ring.
Qed.

#[global] Instance ntimes_proper n : (Proper (SetoidClass.equiv ==> SetoidClass.equiv) (ntimes n)).
Proof.
  intros a b H0.
  induction n.
  simpl;ring.
  simpl.
  rewrite IHn, H0.
  ring.
Defined.

#[global] Instance npow_proper n : (Proper (SetoidClass.equiv ==> SetoidClass.equiv) (fun x => npow x n)).
Proof.
  intros a b H0.
  induction n.
  simpl;ring.
  simpl.
  rewrite IHn, H0.
  ring.
Defined.
Lemma npow_plus x n m: npow x (n+m) == npow x n * npow x m. 
Proof.
 induction m.
 replace (n+0)%nat with n by lia.
 simpl.
 ring.
 replace (n + S m)%nat with (S (n+m)) by lia.
 simpl npow.
 rewrite IHm.
 ring.
Qed.

Lemma npow_one n : npow 1 n == 1.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. ring. Qed.

Lemma ComRingTheory  : ring_theory 0 1 add mul minus opp  equiv.
Proof.

  constructor; intros;unfold minus; try ring;auto.
  apply addI.
Qed.

Lemma ring_eq_mult_eq : forall x y x' y', x == x' -> y == y' -> x * y == x' * y'. 
Proof. intros x y _ _ <- <-;ring. Qed.

Lemma npow_mult x  y n : npow (x*y) n == npow x n * npow y n.
Proof.
  induction n.
  simpl.
  ring.
  simpl.
  rewrite IHn.
  ring.
Qed.

Lemma ntimes_spec `{@EmbedNat A _ _} n x:  ntimes n x == embNat n * x.
Proof.
 induction n.
 simpl.
 rewrite embNat0;ring.
 simpl.
 rewrite embNat_S.
 rewrite IHn.
 ring.
Qed.
End RingTheory.

Section VectorRawRing.
Context `{RawRing}.
#[global] Instance  VectorRawRing m  :  RawRing (A := A^m).
Proof.
induction m;[constructor;intros; apply nil_tuple|].
destruct IHm; constructor.
- apply (tuple_cons 0 zero0).
- apply (tuple_cons 1 one0).
- intros.
  destruct (destruct_tuple_cons X) as [hd0 [tl0 _]].
  destruct (destruct_tuple_cons X0) as [hd1 [tl1 _]].
  apply (tuple_cons (hd0+hd1) (add1 tl0 tl1)).
- intros.
  destruct (destruct_tuple_cons X) as [hd0 [tl0 _]].
  destruct (destruct_tuple_cons X0) as [hd1 [tl1 _]].
  apply (tuple_cons (hd0*hd1) (mul2 tl0 tl1)).
Defined.

#[global] Instance  VectorRawRingWithOpp m `{@RawRingWithOpp A _ _ } :  RawRingWithOpp (A := A^m).
Proof.
  constructor.
  apply (fun x => tuple_map opp x).
Defined.
Lemma vec0_cons {m} : (0 : A^(S m)) = (tuple_cons 0 (0 : A^m)).
Proof.
simpl.
unfold zero.
destruct VectorRawRing.
reflexivity.
Qed.

Lemma vec1_cons {m} : (1 : A^(S m)) = (tuple_cons 1 (1 : A^m)).
Proof.
simpl.
unfold one.
destruct VectorRawRing.
reflexivity.
Qed.

Lemma vec0_nth {m} : forall i,  tuple_nth i (0 : A^m) 0 = 0.
Proof.
induction m.
intros.
simpl.
destruct i;reflexivity.
intros.
rewrite vec0_cons.
destruct i.
rewrite tuple_nth_cons_hd.
reflexivity.
rewrite tuple_nth_cons_tl.
apply IHm.
Qed.

Lemma vec1_nth {m} : forall i,  (i < m) -> tuple_nth i (1 : A^m) 0 = 1.
Proof.
induction m; try lia.
intros.
rewrite vec1_cons.
destruct i.
rewrite tuple_nth_cons_hd.
reflexivity.
rewrite tuple_nth_cons_tl.
apply IHm;lia.
Qed.

Lemma vec_plus_spec {m}  (x y : A^m) : forall i, i < m -> tuple_nth i (x+y) 0 == tuple_nth i x 0 + tuple_nth i y 0.
Proof.
induction m;try lia.
intros.
unfold add at 1.
simpl.
destruct VectorRawRing.
destruct (destruct_tuple_cons x) as [hd [tl0 ->]].
destruct (destruct_tuple_cons y) as [hd1 [tl1 ->]].
destruct i.
rewrite !tuple_nth_cons_hd;reflexivity.
rewrite !tuple_nth_cons_tl.
rewrite IHm;try lia.
reflexivity.
Qed.

Lemma vec_mult_spec {m}  (x y : A^m) : forall i, i < m -> tuple_nth i (x*y) 0 == tuple_nth i x 0 * tuple_nth i y 0.
Proof.
induction m;try lia.
intros.
unfold mul at 1.
simpl.
destruct VectorRawRing.
destruct (destruct_tuple_cons x) as [hd [tl0 ->]].
destruct (destruct_tuple_cons y) as [hd1 [tl1 ->]].
destruct i.
rewrite !tuple_nth_cons_hd;reflexivity.
rewrite !tuple_nth_cons_tl.
rewrite IHm;try lia.
reflexivity.
Qed.

Definition scalar_mult {m} (x : A) (y : A^m) := tuple_map (mul x) y. 

Lemma scalar_mult_spec {m} x y : forall i, i<m -> tuple_nth i (@scalar_mult m x y) 0 == x * (tuple_nth i y 0).
Proof.
  intros.
  unfold scalar_mult.
  rewrite (tuple_map_nth _ _ _ _ 0);auto.
  reflexivity.
Qed.

End VectorRawRing. 

Section VectorSemiRing.
Context `{SemiRing}.
#[global] Instance VectorSemiRing {m} :  SemiRing (A := A^m).  
Proof.
constructor;intros;try reflexivity; try apply (tuple_nth_ext' _ _ 0 0);intros.
- intros a b Heq c d Heq'.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  rewrite !vec_plus_spec;auto.
  rewrite Heq, Heq';reflexivity.
- intros a b Heq c d Heq'.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  rewrite !vec_mult_spec;auto.
  rewrite Heq, Heq';reflexivity.
- rewrite !vec_plus_spec;auto.
  rewrite addA;reflexivity.
- rewrite !vec_plus_spec;auto.
  rewrite addC;reflexivity.
- rewrite !vec_plus_spec;auto.
  rewrite vec0_nth.
  rewrite add0;reflexivity.
- rewrite !vec_mult_spec;auto.
  rewrite mulA;reflexivity.
- rewrite !vec_mult_spec;auto.
  rewrite mulC;reflexivity.
- rewrite !vec_mult_spec;auto.
  rewrite vec0_nth.
  rewrite mul0;reflexivity.
- rewrite !vec_mult_spec;auto.
  rewrite vec1_nth;auto.
  rewrite mul1;reflexivity.
- rewrite !vec_mult_spec, !vec_plus_spec, !vec_mult_spec;auto.
  rewrite distrL;reflexivity.
Defined.

#[global] Instance scalar_mult_proper {m } : Proper (equiv ==> equiv ==> equiv) (scalar_mult (m := m)).
Proof.
  intros a b Heq c d Heq'.
  apply (tuple_nth_ext' _ _ 0 0).
  intros.
  rewrite !scalar_mult_spec;auto.
  rewrite Heq.
   unfold SetoidClass.equiv in Heq'.
   simpl in Heq'.
   destruct c, d.
   simpl in *.
   rewrite (eqlistA_nth_ext _ _ 0 0) in Heq';auto.
  destruct Heq'.
  rewrite H3;try lia.
  reflexivity.
Defined.
End VectorSemiRing.

Notation "x ** y" := (scalar_mult x y) (at level 2).

Section VectorRing.
Context `{Ring}.

#[global] Instance  VectorRing {m}:  Ring (A := A^m).  
Proof.
 constructor.
 apply tuple_map_proper.
 apply H0.
 intros.
 apply (tuple_nth_ext' _ _ 0 0).
 intros.
 rewrite vec_plus_spec;auto.
 setoid_rewrite (tuple_map_nth _ _ _ _ 0);auto.
 rewrite addI.
 rewrite vec0_nth.
 reflexivity.
Defined.
End VectorRing.

Section VectorDiffRing.
Context `{PartialDifferentialRing}.

Definition pdiff_tuple {m} (i : nat) (y : A^m)  :  A^m := tuple_map (pdiff i) y.

Lemma pdiff_tuple_nth {m}  (x : A^m) n : forall i, i < m -> tuple_nth i (pdiff_tuple n x) 0 == pdiff n (tuple_nth i x 0).
Proof.
 intros.
 unfold pdiff_tuple.
 rewrite (tuple_map_nth _ _ _ _ 0);auto.
 reflexivity.
Defined.

#[global] Instance  VectorPDiffRing {m} :  PartialDifferentialRing (A := A^m).  
Proof.
  exists pdiff_tuple.
  - intros n; constructor; intros; try (apply (tuple_nth_ext' _ _ 0 0);intros;rewrite !pdiff_tuple_nth;auto).
    + apply tuple_map_proper; apply pdiff_proper.
    + rewrite !vec_plus_spec;auto.
      rewrite pdiff_plus, !pdiff_tuple_nth;auto.
      reflexivity.
    + rewrite !vec_plus_spec, !vec_mult_spec;auto.
      rewrite derivation_mul, !pdiff_tuple_nth;auto.
      reflexivity.
    + rewrite vec0_nth, vec1_nth; auto.
      apply pdiff_one.
  - intros; apply (tuple_nth_ext' _ _ 0 0);intros;rewrite !pdiff_tuple_nth;auto.
    rewrite pdiff_comm.
    reflexivity.
Defined.

End VectorDiffRing.

Class Sn_invertible `{SemiRing} := {
      inv_Sn  (n : nat) : A; 
      inv_Sn_spec : forall n, (ntimes (S n) 1) * inv_Sn n == 1
  }.
