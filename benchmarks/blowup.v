(* Proofs that the blow-up time of a solution is larger than some T: the solution exists on
   [0, T].  Each proof is one run of the ball solver that reaches T (ric_exists, blow_exists
   and run_solution in theories/examples/existence.v), computed in the kernel when Qed checks the
   proof; the times printed by Qed are the times in the paper.  All proofs together take
   more than 20 minutes, or about 2 minutes with fast_arithmetic. *)
From Stdlib Require Import ZArith QArith.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean ballreals ballsolver real_solver odesolution existence testsystems.

#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

(* y' = 1 + y^2, y(0) = 0, with blow-up at pi/2 = 1.570796... *)
Theorem ric_blowup_after_1_5 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (3 # 2)) y }.
Proof. apply (ric_exists (3 # 2) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_57 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157 # 100)) y }.
Proof. apply (ric_exists (157 # 100) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_5707 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (15707 # 10000)) y }.
Proof. apply (ric_exists (15707 # 10000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem ric_blowup_after_1_57079 : { y : BR -> BR & ivp_solution (fun y => 1 + y * y) 0 0 (inject_Q (157079 # 100000)) y }.
Proof. apply (ric_exists (157079 # 100000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* y' = t^2 + y^2, y(0) = 0, as x0' = 1, x1' = x0^2 + x1^2, with blow-up at 2.003147... *)
Theorem blowup_after_1_9 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (19 # 10)) x }.
Proof. apply (blow_exists (19 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2 # 1)) x }.
Proof. apply (blow_exists (2 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2_002 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2002 # 1000)) x }.
Proof. apply (blow_exists (2002 # 1000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem blowup_after_2_003 : { x : BR -> BR^2 &
  ivp_solution (fun x => t(1; x\_0 * x\_0 + x\_1 * x\_1)) 0 0 (inject_Q (2003 # 1000)) x }.
Proof. apply (blow_exists (2003 # 1000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* the other systems are defined in theories/examples/testsystems.v *)

(* blow-up at 1.181387... *)
Theorem coop_blowup_after_1_1 : { y & is_solution (prepare (E := BR) coop_ivp) (11 # 10) y }.
Proof. apply (run_solution _ (11 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 2.615571... *)
Theorem painleve_blowup_after_2 : { y & is_solution (prepare (E := BR) painleve_ivp) (2 # 1) y }.
Proof. apply (run_solution _ (2 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem painleve_blowup_after_2_3 : { y & is_solution (prepare (E := BR) painleve_ivp) (23 # 10) y }.
Proof. apply (run_solution _ (23 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem painleve_blowup_after_2_4 : { y & is_solution (prepare (E := BR) painleve_ivp) (24 # 10) y }.
Proof. apply (run_solution _ (24 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem painleve_blowup_after_2_5 : { y & is_solution (prepare (E := BR) painleve_ivp) (25 # 10) y }.
Proof. apply (run_solution _ (25 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 0.508644... *)
Theorem waves_blowup_after_0_5 : { y & is_solution (prepare (E := BR) waves_ivp) (1 # 2) y }.
Proof. apply (run_solution _ (1 # 2) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* collision at pi / sqrt 8 = 1.110720... *)
Theorem collision_after_1 : { y & is_solution (prepare (E := BR) collision_ivp) (1 # 1) y }.
Proof. apply (run_solution _ (1 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem collision_after_1_1 : { y & is_solution (prepare (E := BR) collision_ivp) (11 # 10) y }.
Proof. apply (run_solution _ (11 # 10) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem collision_after_1_11 : { y & is_solution (prepare (E := BR) collision_ivp) (111 # 100) y }.
Proof. apply (run_solution _ (111 # 100) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem collision_after_1_1107 : { y & is_solution (prepare (E := BR) collision_ivp) (11107 # 10000) y }.
Proof. apply (run_solution _ (11107 # 10000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 1.730108... *)
Theorem vdpback_blowup_after_1_5 : { y & is_solution (prepare (E := BR) vdpback_ivp) (3 # 2) y }.
Proof. apply (run_solution _ (3 # 2) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

(* blow-up at 1.077386... *)
Theorem heatblow_blowup_after_1 : { y & is_solution (prepare (E := BR) heatblow_ivp) (1 # 1) y }.
Proof. apply (run_solution _ (1 # 1) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem heatblow_blowup_after_1_07 : { y & is_solution (prepare (E := BR) heatblow_ivp) (107 # 100) y }.
Proof. apply (run_solution _ (107 # 100) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem heatblow_blowup_after_1_077 : { y & is_solution (prepare (E := BR) heatblow_ivp) (1077 # 1000) y }.
Proof. apply (run_solution _ (1077 # 1000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Theorem heatblow_blowup_after_1_0773 : { y & is_solution (prepare (E := BR) heatblow_ivp) (10773 # 10000) y }.
Proof. apply (run_solution _ (10773 # 10000) 100 100000 1000). native_cast_no_check (eq_refl true). Time Qed.

Print Assumptions ric_blowup_after_1_57079.
Print Assumptions blowup_after_2_003.
Print Assumptions painleve_blowup_after_2.
