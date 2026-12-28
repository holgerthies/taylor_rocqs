(* Proofs that the blow-up time of a solution is larger than some T: the solution exists on
   [0, T].  Each proof is one run of the ball solver that reaches T (ric_exists and
   blow_exists in theories/examples/existence.v), computed in the kernel when Qed checks the
   proof; the times printed by Qed are the times in the paper.  All proofs together take
   several minutes. *)
From Stdlib Require Import ZArith QArith.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean ballreals real_solver odesolution existence.

#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

(* y' = 1 + y^2, y(0) = 0, with blow-up at pi/2 = 1.570796... *)
Theorem ric_blowup_after_1_5 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (3 # 2)) y }.
Proof. apply (ric_exists (3 # 2) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_57 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157 # 100)) y }.
Proof. apply (ric_exists (157 # 100) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_5707 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (15707 # 10000)) y }.
Proof. apply (ric_exists (15707 # 10000) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_57079 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157079 # 100000)) y }.
Proof. apply (ric_exists (157079 # 100000) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

(* y' = t^2 + y^2, y(0) = 0, as x0' = 1, x1' = x0^2 + x1^2, with blow-up at 2.003147... *)
Theorem blowup_after_1_9 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (19 # 10)) x }.
Proof. apply (blow_exists (19 # 10) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2 # 1)) x }.
Proof. apply (blow_exists (2 # 1) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2_002 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2002 # 1000)) x }.
Proof. apply (blow_exists (2002 # 1000) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2_003 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2003 # 1000)) x }.
Proof. apply (blow_exists (2003 # 1000) 100000 1000). vm_cast_no_check (eq_refl true). Time Qed.

Print Assumptions ric_blowup_after_1_57079.
Print Assumptions blowup_after_2_003.
