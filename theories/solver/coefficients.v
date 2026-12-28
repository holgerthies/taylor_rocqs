(*
   Rational and Gaussian rational coefficients for initial value problems

   Definitions:
     Qr == rationals in lowest terms, the coefficients of real problems
     GQ, mkGQ p q == the Gaussian rational p + i q, the coefficients of complex problems
     QrConst q == the constant q in a polynomial expression (polyivp.v)
*)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra archimedean polyivp.

(** * Rational coefficients in lowest terms *)
Record Qr := mkQr { qr : Q }.
#[global] Instance Qr_setoid : Setoid Qr.
Proof. exists (@eq Qr). split; auto. intros a b c -> ->; auto. Defined.
#[global] Instance Qr_rawRing : @RawRing Qr _ :=
  {| zero := mkQr 0; one := mkQr 1;
     add := fun a b => mkQr (Qred (QArith_base.Qplus (qr a) (qr b)));
     mul := fun a b => mkQr (Qred (QArith_base.Qmult (qr a) (qr b))) |}.
#[global] Instance Qr_rawRingWithOpp : @RawRingWithOpp Qr _ _ :=
  {| opp := fun a => mkQr (QArith_base.Qopp (qr a)) |}.
#[global] Instance Qr_rawFieldOps : @RawFieldOps Qr _ _ _ :=
  {| inject_Q := fun q => mkQr (Qred q); abs := fun a => mkQr (Qabs (qr a));
     max := fun a b => mkQr (Qmax (qr a) (qr b)); inv_approx := fun a => mkQr (Qinv (qr a));
     upper := fun a => Z.to_nat (Qceiling (qr a)) |}.

Definition toQr (q : Q) : Qr := mkQr (Qred q).
Coercion toQr : Q >-> Qr.
Definition QrConst (q : Q) : PolyExpr Qr := PConst (toQr q).
Coercion QrConst : Q >-> PolyExpr.

Arguments tuple_cons {A n} & x t.

(** * Gaussian rationals *)
Record GQ := mkGQ { gre : Q; gim : Q }.

#[global] Instance GQ_setoid : Setoid GQ.
Proof. exists (@eq GQ). split; auto. intros a b c -> ->; auto. Defined.

#[global] Instance GQ_rawRing : @RawRing GQ _ :=
  {| zero := mkGQ 0 0; one := mkGQ 1 0;
     add := fun a b => mkGQ (Qred (gre a + gre b)%Q) (Qred (gim a + gim b)%Q);
     mul := fun a b => mkGQ (Qred (gre a * gre b - gim a * gim b)%Q) (Qred (gre a * gim b + gim a * gre b)%Q) |}.
#[global] Instance GQ_rawRingWithOpp : @RawRingWithOpp GQ _ _ :=
  {| opp := fun a => mkGQ (- gre a)%Q (- gim a)%Q |}.
