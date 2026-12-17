(* Power series initial value problems  y' = F(y), y(0) = 0  with F a vector of Hurwitz
   series in d variables, as an instance of formal solutions.  The role of evaluation at
   the initial value is played by the constant coefficient, i.e. evaluation at 0. *)
From Stdlib Require Import Psatz Arith List Setoid Classes.SetoidClass.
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

(* the i-th variable x_i: coefficient 1 at e_i and 0 elsewhere *)
Definition hurwitz_var (i : nat) : H[J, K] := fun a => if idx_eq_dec a (idx_unit i) then 1 else 0.

Lemma idx_unit_neq0 i : (i < idx_dim)%nat -> idx0 <> idx_unit i.
Proof.
  intros Hi E. apply (f_equal to_mi) in E. unfold idx0 in E. rewrite to_of_mi, to_mi_unit in E.
  apply (f_equal (mi_coord idx_dim i)) in E. rewrite mi_coord0, mi_coord_unit_same in E; lia.
Qed.

Lemma hurwitz_var_const i : (i < idx_dim)%nat -> hurwitz_const (hurwitz_var i) == 0.
Proof.
  intros Hi. unfold hurwitz_const, hurwitz_var.
  destruct (idx_eq_dec idx0 (idx_unit i)) as [E|_]; [exfalso; exact (idx_unit_neq0 i Hi E)|reflexivity].
Qed.

Lemma hurwitz_var_pdiff_same i : (i < idx_dim)%nat -> pdiff i (hurwitz_var i) == 1.
Proof.
  intros Hi a. change (hurwitz_pdiff i (hurwitz_var i) a == (if idx_eq_dec a idx0 then 1 else 0)).
  unfold hurwitz_pdiff, hurwitz_var. replace (Nat.ltb i idx_dim) with true by (symmetry; apply Nat.ltb_lt; exact Hi).
  destruct (idx_eq_dec (idx_add a (idx_unit i)) (idx_unit i)) as [E|E];
    destruct (idx_eq_dec a idx0) as [E'|E']; try reflexivity; exfalso.
  - apply E'. apply to_mi_inj. apply (f_equal to_mi) in E. rewrite to_mi_add, to_mi_unit in E.
    unfold idx0; rewrite to_of_mi. apply (mi_add_unit_inj idx_dim i); [exact Hi|].
    rewrite E, mi_add_comm, mi_add0. reflexivity.
  - apply E. subst a. apply to_mi_inj. rewrite to_mi_add, to_mi_unit. unfold idx0; rewrite to_of_mi.
    rewrite mi_add_comm, mi_add0. reflexivity.
Qed.

Lemma hurwitz_var_pdiff_other i j : j <> i -> pdiff j (hurwitz_var i) == 0.
Proof.
  intros N a. change (hurwitz_pdiff j (hurwitz_var i) a == 0).
  unfold hurwitz_pdiff, hurwitz_var. destruct (Nat.ltb j idx_dim) eqn:L; [|reflexivity].
  destruct (idx_eq_dec (idx_add a (idx_unit j)) (idx_unit i)) as [E|_]; [exfalso|reflexivity].
  apply (f_equal to_mi) in E. rewrite to_mi_add, !to_mi_unit in E.
  apply (f_equal (mi_coord idx_dim j)) in E.
  rewrite mi_coord_add_unit in E by (apply Nat.ltb_lt; exact L).
  rewrite mi_coord_unit_other in E by exact N. lia.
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

(* the i-th component y_i = tau(x_i) of the formal solution satisfies
   y_i' = tau(F_i) and y_i(0) = 0 *)
Theorem power_series_solution_component (F : P^d) i : (i < d)%nat ->
  pdiff 0 (taylor_map (lie_deriv F) hurwitz_const (hurwitz_var i))
    == taylor_map (lie_deriv F) hurwitz_const (F\_i)
  /\ hhead (taylor_map (lie_deriv F) hurwitz_const (hurwitz_var i)) == 0.
Proof.
  intros Hi. destruct (proj1 (power_series_ode_formal_solution F)) as [Hhom Hd Hh]. split.
  - rewrite <- Hd. rewrite (lie_deriv_variable F (hurwitz_var i) i Hi); [reflexivity|..].
    + apply hurwitz_var_pdiff_same; exact Hi.
    + intros j _ N; apply hurwitz_var_pdiff_other; exact N.
  - rewrite Hh. apply hurwitz_var_const; exact Hi.
Qed.
End PowerSeriesODE.
