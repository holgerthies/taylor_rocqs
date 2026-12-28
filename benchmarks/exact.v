(* The exact runs of theories/solver/trajectory.v over the Cauchy reals and the ball reals,
   and the ball solver on the same steps, extracted to compare their running times
   (exact_main.ml).  All steps have size 1/64 and weight 1. *)
From Stdlib Require Import ZArith QArith List.
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.
From Stdlib Require Import Reals.Abstract.ConstructiveReals ConstructiveCauchyReals ConstructiveRcomplete.
Require Import tuple algebra archimedean powers polyivp normedspace ball ballreals trajectory ballsolver real_solver testsystems coefficients.

Section ExactRun.
Context {CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
#[local] Instance rational_coeff : CoeffVal Qr (CRcarrier CR) := fun c => inject_Q (qr c).

(* the first component of the point after n steps *)
Definition exact_point {d} (ivp : APIVP (C := Qr) (d := S d)) n : CRcarrier CR :=
  tuple_nth 0 (exact_run (pE (E := CRcarrier CR) d ivp.(ivp_rhs)) (tuple_map c_val ivp.(ivp_y0))
                 (fun _ => qpow 2 0) (fun _ => (1#64)%Q) n) (inject_Q 0).
End ExactRun.

(* approximations with error at most 2^-k; ball k + 2 of a ball real has radius at most 2^-k,
   and the ball solver works with 10 additional bits, and fails if the radius is larger than 2^-k *)
Definition cauchy_approx {d} (ivp : APIVP (C := Qr) (d := S d)) n k : Q :=
  seq (exact_point (CR := CRealConstructive) ivp n) (- Z.of_nat k).
Definition ball_approx {d} (ivp : APIVP (C := Qr) (d := S d)) n k : Q :=
  let j := N.of_nat (k + 2) in ball_center j (bs (exact_point (CR := BRealConstructive) ivp n) j).
Definition solver_approx {d} (ivp : APIVP (C := Qr) (d := S d)) n k : option Q :=
  let w := (k + 10)%nat in
  match brun (Bt := ball) (prepare (E := BR) ivp k) (Z.of_nat w) (Nat.div2 k + 2) (repeat 6%Z n) with
  | Some y => let b := tuple_nth 0 y (B 0 0) in
              if Z.leb (e b) (2 ^ 10) then Some (ball_center (N.of_nat w) b) else None
  | None => None
  end.

Definition exp_exact := (cauchy_approx exp_ivp, ball_approx exp_ivp, solver_approx exp_ivp).
Definition ric_exact := (cauchy_approx ric_ivp, ball_approx ric_ivp, solver_approx ric_ivp).
Definition osc_exact := (cauchy_approx osc_ivp, ball_approx osc_ivp, solver_approx osc_ivp).
Set Extraction Output Directory ".".
Set Warnings "-extraction-opaque-accessed".
Extraction "exact.ml" exp_exact ric_exact osc_exact.
