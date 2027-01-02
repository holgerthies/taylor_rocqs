(*
   Lower bounds on blow-up times

   If a run of the solver reaches T, then the solution exists on [0, T]. See
   benchmarks/blowup.v for concrete T.

   Main results:
     run_solution : there is a solution on [0, T] if the run reaches T
*)
From Stdlib Require Import ZArith QArith List Lia.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polynomial mpolynomial polyivp coefficients ball ballreals ballsolver real_solver.
Require Import derivative odesolution polyode correctness.
Import ListNotations.

#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.

Section Run.
Context {Bt : Type} `{PB : BallType Qr Bt} `{BO : !BallOps Bt} `{CB : !CoeffBall Qr Bt} `{BA : !BallApprox BR Bt} `{TB : !ToBall Bt}.
Context `{BS : !BallSound (CR := BRealConstructive) (E := BR) (Bt := Bt)} `{AS : !ApproxSound (CR := BRealConstructive) (E := BR) (Bt := Bt)}
  `{CS : !CoeffsSound (CR := BRealConstructive) (E := BR) (Bt := Bt) (C := Qr)} `{TS : !ToBallSound Bt}.

Theorem run_solution {d} {ivp : APIVP (C := Qr) (d := S d)} (D : ivp_data (E := BR) ivp) (T : Q) Nmax k wmax :
  reaches T (snd (choose_steps (Bt := Bt) D T Nmax k wmax)) = true ->
  { y & is_solution D T y }.
Proof.
  intros [L HT]%reaches_spec. destruct (trajectory_correct (Bt := Bt) D T Nmax k wmax L) as [y [[[X _] _] _]].
  exists y. refine (ivp_solution_change _ _ _ _ _ _ _ _ _ _ _ X); try reflexivity. apply archimedean.Qle, HT.
Qed.
End Run.
