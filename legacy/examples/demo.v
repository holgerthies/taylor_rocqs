(** Demo for the IVP solver using Cauchy Reals and Intervals *)

(* PIVPs with rational coefficients can be defined abstractly *)

Require Import algebra ode polynomial.
From Stdlib Require Import Psatz. 
From Stdlib Require Import List.
Require Import tuple.
From Stdlib Require Import Setoid.
From Stdlib Require Import Classes.SetoidClass.
Require Import combinatorics.
Require Import archimedean realanalytic pivp coqrationals.
Import ListNotations.
From Stdlib Require Import QArith.
Open Scope poly_scope.



(** Part 1: Solutions over Cauchy Reals **)
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
From Stdlib.Reals Require Import ConstructiveCauchyReals.
From Stdlib.Reals.Cauchy Require Import ConstructiveRcomplete.
Require Import coqreals.

Require Import crealcomputable.
Definition RQ := CRcarrier CRealComputable.

(*helper function for printing *)
 Definition  seq_tuple {d} (p : (RQ * tuple d RQ))  (z : Z): Q * list Q.
 Proof.
   destruct p.
   destruct t.
   apply ((seq r z) , (map (fun x => (seq x z)) x)).
 Defined.

Definition tan_ivp_abstr : APIVP := {|
     ivp_rhs := t(1+vx^2);
     ivp_y0 := t(0)
 |}.

(* y' = 1/(1+y^2) reformulated as PIVP *)
Definition atan_ivp_abstr : APIVP := {|
  ivp_rhs := t(PConst 1; vz;  -2 * vx * vz^2 );
  ivp_y0 := t(0;0;1)                                  
 |}.

Definition tan_ivp_rq := convert_pivp (A:=RQ) tan_ivp_abstr.
(* Definition atan_ivp_rq := convert_pivp (A:=RQ) atan_ivp_abstr. *)

(* same IVP but without overhead for conversion *)
Close Scope Q_scope.
(* direct definitions for faster computation *)
Definition tan_ivp_rq' : PIVP (A:=RQ) := {|
     pf := t([1;0;1]);
     py0 := t(0)
|}.
Definition neg2 : RQ := inject_Z (-2).
Definition atan_ivp_rq' : PIVP (A:=RQ) := {|
     pf := t([[1]];[[[0;1]]];[0;[[0;0;neg2]]]);
     py0 := t(0;0;1)
  |}.


(* Definition tan_exact := (pivp_solution_max tan_ivp_rq.(pf) tan_ivp_rq.(py0)). *)
(* faster versions *)
Definition tan_exact := (pivp_solution_max tan_ivp_rq'.(pf) tan_ivp_rq'.(py0)).
Definition atan_exact := (pivp_solution_max atan_ivp_rq'.(pf) atan_ivp_rq'.(py0)).

Eval vm_compute in (seq_tuple (tan_exact) (-5)).
Eval vm_compute in (seq_tuple (atan_exact) (-2)).

(** Part 2: Solutions using coq interval **)

Require Import interval interval_string iode.

From Stdlib Require Import Strings.String.
Open Scope string_scope.
Module IIVP_params  <: IIVP_PARAMS.
  Definition prec := 30%positive. (* interval precision *)
  Definition order := 20%nat. (* taylor expansion order *)
  Definition max_steps := 1000%nat. (* max number of iterations *)
  Definition step_factor := (Q2Fa 0.25) (* factor of max step size for each step *).
End IIVP_params.  



Module IIVP  := IIVP IIVP_params.
Import IIVP.

Definition tan_ivp_i : PIVP (A:=I) := {|
     pf := t([1;0;1]);
     py0 := t(0)
|}.
Definition atan_ivp_i : PIVP (A:=I) := {|
     pf := t([[1]];[[[0;1]]];[0;[[0;0;Z2I (-2)]]]);
     py0 := t(0;0;1)
  |}.

Definition duffing_ivp_abstr : APIVP := {|
  ivp_rhs := t(
    vy;
    vx - vx^3
  );
  ivp_y0 := t(1; 0)
|}.
Definition spiral_ivp_abstr : APIVP := {|
  ivp_rhs := t(
    10%Q*vy - vx*(vx^2 + vy^2);
    (-10)%Q*vx - vy*(vx^2 + vy^2)
  );
  ivp_y0 := t(1; 0)
|}.

Definition bend_ivp : APIVP := {|
  ivp_rhs := t(
    vy;
    -vx + 2%Q*vx^2
  );
  ivp_y0 := t(0.1%Q; 1)
|}.

Definition spiral_ivp_fast : PIVP (A:=I) := {|
     pf := t([[0;(Z2I 25)]; [0;0;Z2I (-1)]; []; [Z2I (-1)]]; [[0;0;0;Z2I (-1)]; [Z2I (-25)]; [0;Z2I(-1)]]);
     py0 := t(archimedean.inject_Q (A:=I) 0.2;1)
  |}.
Definition double_well_ivp : APIVP := {|
  ivp_rhs := t(
    vy;
    -vx*(vx^2 - 1%Q) - vy
  );
  ivp_y0 := t(0.2%Q; 1)
|}.
Section IVP_def.
  Local Open Scope Q_scope.
  Local Open Scope poly_scope.
  Local Abbreviation x := (PVar 0).
  Local Abbreviation y := (PVar 1).
  Local Abbreviation z := (PVar 2).
  Definition p1 := 25*y - x * (x^2 + y^2).
  Definition p2 := -25*x - y * (x^2 + y^2).
  Definition spiral_ivp_f := t(p1;p2).
  Definition spiral_ivp_y0 := t(0.2;1).
End IVP_def.
Definition spiral_ivp_i := convert_pivp (A:=I) spiral_ivp_abstr.
(* If python3 is not on the PATH, say where it is:
   SetPythonPath "/path/to/python3". *)
Goal True.
  Time plot_trajectory spiral_ivp_f spiral_ivp_y0 100.
  itraj spiral_ivp_i.(pf) spiral_ivp_i.(py0) 0 10.
  (* itraj atan_ivp_i.(pf) atan_ivp_i.(py0) 0 5. *)
  exact Logic.I.
Qed.
