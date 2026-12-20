(* The rationals as an instance of the algebra classes (copied from coqrationals.v,
   without its dependency on ode.v). *)
Require Import combinatorics.
Require Import algebra archimedean.
Require Import polynomial.

From Stdlib Require Import Setoid.
From Stdlib Require Import Classes.SetoidClass.
From Stdlib Require Import QArith.
From Stdlib Require Import Znat.   (* positive_nat_Z, no longer transitive *)
Require Import tuple.

From Stdlib Require Import Psatz.
From Stdlib Require Import List.
From Stdlib Require Import QOrderedType Qabs.

Import ListNotations.

#[global] Instance Q_rawRing : (@RawRing Q _).
Proof.
  constructor.
  apply 0.
  apply 1.
  apply Qplus.
  apply Qmult.
Defined.


#[global] Instance Q_rawRingWithOpp: (@RawRingWithOpp Q _ _).
Proof.
  constructor.
  apply Qopp.
Defined.
Definition Qupper : Q -> nat.
Proof.
 intros x.
 destruct (Qarchimedean x).
 apply (Pos.to_nat x0).
Defined.
#[global] Instance Q_rawFieldOps: (@RawFieldOps Q _ _ _).
Proof.
  constructor.
  apply (fun x => x).
  apply Qabs.
  apply Qminmax.Qmax.
  apply Qinv.
  apply Qupper.
Defined.

#[global] Instance R_comSemiRing : SemiRing (A := Q).
Proof.
  constructor;simpl;intros; try ring.
  apply Qplus_comp.
  apply Qmult_comp.
Defined.

#[global] Instance R_comRing : Ring (A := Q).
Proof.
  constructor;intros;simpl;try ring.
  apply Qopp_comp.
Defined.
Definition Q_inv' x : (not (x == 0)) -> Q.
Proof.
  intros.
  apply (Qinv x).
Defined.

Transparent Qabs.



  
    



