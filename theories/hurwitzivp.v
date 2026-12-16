(* Power series initial value problems  y' = F(y), y(0) = 0  with F a vector of Hurwitz
   series in d variables, as an instance of formal solutions.  The role of evaluation at
   the initial value is played by the constant coefficient, i.e. evaluation at 0. *)
From Stdlib Require Import List Setoid Classes.SetoidClass.
Require Import algebra multiindex indexset hurwitz tuple liederiv formalsolution.
Open Scope algebra_scope.

Section HurwitzConstant.
Context {J : Type} `{IndexSet J}.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.

(* the constant coefficient *)
Definition hurwitz_const (f : H[J, K]) : K := f idx0.

#[global] Instance hurwitz_const_hom : SemiRingHom hurwitz_const.
Proof.
  unfold hurwitz_const; constructor.
  - intros f g E; apply E.
  - reflexivity.
  - simpl; destruct (idx_eq_dec idx0 idx0) as [_|E]; [reflexivity|contradiction].
  - reflexivity.
  - intros f g; simpl; unfold hurwitz_mul.
    rewrite wsum_splits; change idx0 with (of_mi (J := J) (mi0 idx_dim)) at 1.
    rewrite to_of_mi; apply mi_wsum0.
Qed.
End HurwitzConstant.

Section PowerSeriesODE.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Context {d : nat}.
Abbreviation P := H[multi_index d, K].

(* the formal solution of the power series IVP exists and is unique *)
Theorem power_series_ode_formal_solution (F : P^d) :
  formal_solution (lie_deriv F) hurwitz_const (taylor_map (lie_deriv F) hurwitz_const)
  /\ forall phi, formal_solution (lie_deriv F) hurwitz_const phi ->
           forall p, phi p == taylor_map (lie_deriv F) hurwitz_const p.
Proof.
  split; [apply taylor_map_formal_solution | apply formal_solution_unique].
  all: first [apply lie_deriv_derivation | typeclasses eauto].
Qed.
End PowerSeriesODE.
