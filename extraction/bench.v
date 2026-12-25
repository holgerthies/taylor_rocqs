(* The runs of bench.sh in Rocq: endpoint_row gives the precision, the number of steps, the
   time and the final balls *)
From Stdlib Require Import ZArith QArith List.
Require Import tuple polyivp complex ball breal ballsolver ballreal complexball ballrun testsystems.

Definition exp_data := prepare (E := BR) exp_ivp 40.
Definition ric_data := prepare (E := BR) ric_ivp 40.
Definition osc_data := prepare (E := BR) osc_ivp 40.
Definition vdp_data := prepare (E := BR) vdp_ivp 20.
Definition lorenz_data := prepare (E := BR) lorenz_ivp 20.
Definition clin_data := prepare (E := @cx BRealConstructive) clin_ivp 20.

Time Eval vm_compute in endpoint_row (Bt := ball) exp_data (35#32) 1000 40.
Time Eval vm_compute in endpoint_row (Bt := ball) ric_data (57#64) 1000 40.
Time Eval vm_compute in endpoint_row (Bt := ball) osc_data (21#8) 1000 40.
Time Eval vm_compute in endpoint_row (Bt := ball) osc_data (5#8) 1000 160.
Time Eval vm_compute in endpoint_row (Bt := ball) vdp_data (5#8) 1000 40.
Time Eval vm_compute in endpoint_row (Bt := ball) vdp_data (5#8) 1000 80.
Time Eval vm_compute in endpoint_row (Bt := ball) lorenz_data (5#512) 1000 40.
Time Eval vm_compute in endpoint_row (Bt := cball) clin_data 1 1000 40.
Time Eval vm_compute in endpoint_row (Bt := cball) clin_data 4 1000 80.
