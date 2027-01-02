(*
   The integers and rational numbers used for the computations on balls

   An instance of Arithmetic selects the types with which the solver computes, for example at
   the beginning of a file:

     #[local] Existing Instance standard_arithmetic.

   Without an instance it computes with Z and Q.  bignums/fast_arithmetic.v has an instance
   with machine integers.

   Definitions:
     Arithmetic == types of integers and rational numbers with the operations needed for
         balls, and their specifications in Z and Q
     standard_arithmetic == Z and Q
     rat_pow x n == x^n
     rat_err w k q n == the truncation error 2^k 2 q^n in units of 2^-w, rounded up
*)
From Stdlib Require Import ZArith QArith Qround.
Require Import powers ball.

Class Arithmetic := {
  integer : Type;
  int_of_Z : Z -> integer;
  Z_of_int : integer -> Z;
  int_add : integer -> integer -> integer;
  int_sub : integer -> integer -> integer;
  int_mul : integer -> integer -> integer;
  int_opp : integer -> integer;
  int_abs : integer -> integer;
  int_shiftr : integer -> integer -> integer;
  Z_of_int_of_Z x : Z_of_int (int_of_Z x) = x;
  int_add_spec a b : Z_of_int (int_add a b) = (Z_of_int a + Z_of_int b)%Z;
  int_sub_spec a b : Z_of_int (int_sub a b) = (Z_of_int a - Z_of_int b)%Z;
  int_mul_spec a b : Z_of_int (int_mul a b) = (Z_of_int a * Z_of_int b)%Z;
  int_opp_spec a : Z_of_int (int_opp a) = (- Z_of_int a)%Z;
  int_abs_spec a : Z_of_int (int_abs a) = Z.abs (Z_of_int a);
  int_shiftr_spec a n : Z_of_int (int_shiftr a n) = Z.shiftr (Z_of_int a) (Z_of_int n);

  rational : Type;
  rat_of_Q : Q -> rational;
  Q_of_rat : rational -> Q;
  rat_mul : rational -> rational -> rational;
  rat_ceiling : rational -> Z;
  Q_of_rat_of_Q q : (Q_of_rat (rat_of_Q q) == q)%Q;
  rat_mul_spec a b : (Q_of_rat (rat_mul a b) == Q_of_rat a * Q_of_rat b)%Q;
  rat_ceiling_spec a : rat_ceiling a = Qceiling (Q_of_rat a)
}.

Definition standard_arithmetic : Arithmetic.
Proof.
  refine {| int_of_Z x := x; Z_of_int x := x; int_add := Z.add; int_sub := Z.sub; int_mul := Z.mul;
    int_opp := Z.opp; int_abs := Z.abs; int_shiftr := Z.shiftr;
    rat_of_Q q := q; Q_of_rat q := q; rat_mul := Qmult; rat_ceiling := Qceiling |}; reflexivity.
Defined.

Section Error.
Context `{Arithmetic}.

Fixpoint rat_pow (x : rational) (n : nat) : rational :=
  match n with O => rat_of_Q 1 | S n => rat_mul x (rat_pow x n) end.

Lemma rat_pow_spec x n : (Q_of_rat (rat_pow x n) == qpow (Q_of_rat x) n)%Q.
Proof. induction n as [|n IH]; cbn [rat_pow qpow]; [apply Q_of_rat_of_Q|]. rewrite rat_mul_spec, IH. reflexivity. Qed.

Lemma qpow_comp x y n : (x == y)%Q -> (qpow x n == qpow y n)%Q.
Proof. intros E. induction n as [|n IH]; cbn [qpow]; [reflexivity|]. apply Qmult_comp; assumption. Qed.

Definition rat_err (w : Z) (k : nat) (q : Q) (n : nat) : Z :=
  rat_ceiling (rat_mul (rat_of_Q (qpow 2 k * 2 * inject_Z (Z.shiftl 1 w))) (rat_pow (rat_of_Q q) n)).

Lemma rat_err_spec w k q n : rat_err w k q n = ulps w (qpow 2 k * (2 * qpow q n)).
Proof.
  unfold rat_err, ulps. rewrite rat_ceiling_spec. apply Qceiling_comp.
  rewrite rat_mul_spec, Q_of_rat_of_Q, rat_pow_spec, (qpow_comp _ _ n (Q_of_rat_of_Q q)). ring.
Qed.
End Error.
