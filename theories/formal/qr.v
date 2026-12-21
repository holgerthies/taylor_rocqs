(* Rationals kept in lowest terms, so that coefficients computed from them stay small.
   They are the coefficient type of the real solver; a rational q is read as the
   coefficient or initial value Qred q. *)
From Stdlib Require Import QArith Qround Qabs Qminmax ZArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import algebra archimedean tuple polyivp.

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

(* rationals in tuples t(q; ...) of expected type Qr^n are read as Qr *)
Arguments tuple_cons {A n} & x t.
