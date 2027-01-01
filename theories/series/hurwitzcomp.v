(*
   Composition of Hurwitz series, and ODEs with power series as right-hand side

   Definitions:
     hurwitz_const f == the constant coefficient f(0)
     hurwitz_var i == the variable x_i as a series
     dpow f k == the divided power (f - f(0))^k / k!, defined without division
     hcomp y g == the composition of g with the univariate series y_0, ..., y_(d-1)
     formal_solution_comp i == the i-th component of the formal solution of y' = F(y),
         y(0) = 0, for a vector F of Hurwitz series

   Main results:
     hcomp_hom : composition with y is a homomorphism of semirings
     hcomp_chain_rule, chain_rule_unique : the chain rule, which determines the
         composition
     power_series_ode_formal_solution : the formal solution of y' = F(y), y(0) = 0
         exists and is unique
     taylor_map_comp : the Taylor map is composition with the formal solution
     power_series_formal_ivp : the formal solution satisfies y_i' = F_i o y, y_i(0) = 0
*)
From Stdlib Require Import Psatz Arith List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra multiindex hurwitz formalsolution.

(** * Power series as right-hand sides *)
Open Scope algebra_scope.

Section HurwitzConstant.
Context {J : Type} `{IndexSet J}.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.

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

Theorem power_series_ode_formal_solution (F : P^d) :
  formal_solution (lie_deriv F) hurwitz_const (taylor_map (lie_deriv F) hurwitz_const)
  /\ forall phi, formal_solution (lie_deriv F) hurwitz_const phi ->
           forall p, phi p == taylor_map (lie_deriv F) hurwitz_const p.
Proof.
  split; [apply taylor_map_formal_solution | apply formal_solution_unique].
  all: first [apply lie_deriv_derivation | typeclasses eauto].
Qed.

Lemma power_series_solution_component (F : P^d) i : (i < d)%nat ->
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

(** * Composition *)
Open Scope algebra_scope.

Section TimeSeriesFacts.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).

Lemma hurwitz_mul_upto (f f' g g' : H[nat, K]) n :
  (forall k, (k <= n)%nat -> f k == f' k) -> (forall k, (k <= n)%nat -> g k == g' k) ->
  hurwitz_mul f g n == hurwitz_mul f' g' n.
Proof.
  intros Hf Hg. unfold hurwitz_mul. rewrite !nat_splits_eq, !nat_wsum.
  apply sum_ext; intros k Hk. rewrite Hf, Hg by lia. reflexivity.
Qed.

Lemma hurwitz_sum_at (f : nat -> H[nat, K]) m n : sum f m n == sum (fun i => f i n) m.
Proof.
  induction m as [|m IH]; [reflexivity|].
  pose proof (sum_S f m) as E. specialize (E n). rewrite E, sum_S, <- IH. reflexivity.
Qed.

Lemma hom_sum {R : Type} `{SemiRing (A := R)} (phi : R -> H[nat, K]) `{!SemiRingHom phi} (f : nat -> R) m :
  phi (sum f m) == sum (fun i => phi (f i)) m.
Proof.
  induction m as [|m IH]; [apply hom_zero|].
  rewrite !sum_S, hom_add, IH. reflexivity.
Qed.
End TimeSeriesFacts.

Section DividedPowers.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Abbreviation T := H[nat, K].
Add Ring TRing : (ComSemiRingTheory (A := T)).

Fixpoint dpow (y : T) (k : nat) : T :=
  match k with
  | O => 1
  | S k => fun n => match n with O => 0 | S m => (dpow y k * pdiff 0 y) m end
  end.

Lemma pdiff_one_nat : pdiff 0 (1 : T) == 0.
Proof.
  intros n. rewrite pdiff0_nat. change ((if idx_eq_dec (J := nat) (S n) idx0 then 1 else 0) == 0).
  destruct (idx_eq_dec _ _) as [E|_]; [discriminate E|reflexivity].
Qed.

Lemma dpow_pdiff y k : pdiff 0 (dpow y k) == match k with O => 0 | S k => dpow y k * pdiff 0 y end.
Proof. destruct k; [apply pdiff_one_nat|]. intros n. rewrite pdiff0_nat. reflexivity. Qed.

Lemma hurwitz_mul_nat (f g : T) n :
  (f * g) n == sum (fun k => ntimes (binomial n k) (f k * g (n - k)%nat)) (S n).
Proof. change (hurwitz_mul f g n == sum (fun k => ntimes (binomial n k) (f k * g (n - k)%nat)) (S n)).
  unfold hurwitz_mul. rewrite nat_splits_eq, nat_wsum. reflexivity. Qed.

Lemma mul_low (f g : T) p q n : (forall j, (j < p)%nat -> f j == 0) -> (forall j, (j < q)%nat -> g j == 0) ->
  (n < p + q)%nat -> (f * g) n == 0.
Proof.
  intros Hf Hg Hn. rewrite hurwitz_mul_nat. apply sum_zero; intros j Hj.
  destruct (Nat.lt_ge_cases j p) as [Hj'|Hj']; [rewrite Hf by exact Hj'|rewrite (Hg (n - j)%nat) by lia];
    (transitivity (ntimes (binomial n j) 0); [apply ntimes_proper; ring|apply ntimes_zero]).
Qed.

Lemma dpow_low y k n : (n < k)%nat -> dpow y k n == 0.
Proof.
  revert n; induction k as [|k IH]; intros n Hn; [lia|].
  destruct n as [|n]; [reflexivity|]. simpl.
  apply (mul_low _ _ k 0); [exact IH|intros; lia|lia].
Qed.

Fixpoint mdpow (d : nat) (y : nat -> T) : multi_index d -> T :=
  match d return multi_index d -> T with
  | O => fun _ => 1
  | S d' => fun a => dpow (y 0%nat) (fst a) * mdpow d' (fun i => y (S i)) (snd a)
  end.

Lemma mdpow_low d y a n : (n < mi_degree d a)%nat -> mdpow d y a n == 0.
Proof.
  revert y n; induction d as [|d IH]; intros y n Hn; [simpl in Hn; lia|].
  destruct a as [k b]. simpl in *. apply (mul_low _ _ k (mi_degree d b)); [|intros j Hj; apply IH, Hj|lia].
  intros j Hj; apply dpow_low, Hj.
Qed.

Lemma mdpow_zero d y : mdpow d y (mi0 d) == 1.
Proof. revert y; induction d as [|d IH]; intros y; [reflexivity|]. cbn [mdpow mi0 fst snd dpow]. rewrite IH. ring. Qed.

Fixpoint mi_dec (d : nat) (i : nat) : multi_index d -> multi_index d :=
  match d return multi_index d -> multi_index d with
  | O => fun a => a
  | S d' => fun a => match i with O => (pred (fst a), snd a) | S i' => (fst a, mi_dec d' i' (snd a)) end
  end.

Lemma mi_dec_add_unit d i b : (i < d)%nat -> mi_dec d i (mi_add d b (mi_unit d i)) = b.
Proof.
  revert i b; induction d as [|d IH]; intros i b Hi; [lia|].
  rewrite mi_add_unit. destruct b as [k b], i as [|i]; simpl; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.

Lemma mdpow_pdiff d y a : pdiff 0 (mdpow d y a) ==
  sum (fun i => if Nat.eqb (mi_coord d i a) 0 then 0 else mdpow d y (mi_dec d i a) * pdiff 0 (y i)) d.
Proof.
  revert y a; induction d as [|d IH]; intros y a; [apply pdiff_one_nat|].
  destruct a as [k b]. cbn [mdpow fst snd mi_coord mi_dec]. rewrite (derivation_mul (D := pdiff 0)), IH, sum_S_fun, dpow_pdiff.
  apply add_proper.
  - cbn [mi_coord mi_dec mdpow fst snd]. destruct k as [|k]; cbn [Nat.eqb pred]; ring.
  - rewrite sum_mult. apply sum_ext; intros i _. cbn [mi_coord mi_dec mdpow fst snd].
    destruct (Nat.eqb _ 0); ring.
Qed.

Fixpoint msum (d : nat) (N : nat) : (multi_index d -> K) -> K :=
  match d return (multi_index d -> K) -> K with
  | O => fun f => f tt
  | S d' => fun f => sum (fun k => msum d' (N - k) (fun b => f (k, b))) (S N)
  end.

Lemma msum_ext d N f g : (forall a, f a == g a) -> msum d N f == msum d N g.
Proof.
  revert N f g; induction d as [|d IH]; intros N f g E; [apply E|].
  apply sum_ext; intros k _. apply IH. intros b. apply E.
Qed.

Lemma msum_zero d N f : (forall a, f a == 0) -> msum d N f == 0.
Proof.
  revert N f; induction d as [|d IH]; intros N f E; [apply E|].
  apply sum_zero; intros k _. apply IH. intros b. apply E.
Qed.

Lemma msum_plus d N f g : msum d N f + msum d N g == msum d N (fun a => f a + g a).
Proof.
  revert N f g; induction d as [|d IH]; intros N f g; [reflexivity|].
  simpl. rewrite sum_plus. apply sum_ext; intros k _. apply IH.
Qed.

Lemma msum_mult d N x f : x * msum d N f == msum d N (fun a => x * f a).
Proof.
  revert N f; induction d as [|d IH]; intros N f; [reflexivity|].
  simpl. rewrite sum_mult. apply sum_ext; intros k _. apply IH.
Qed.

Lemma msum_ntimes d N c f : ntimes c (msum d N f) == msum d N (fun a => ntimes c (f a)).
Proof.
  revert N f; induction d as [|d IH]; intros N f; [reflexivity|].
  simpl. rewrite ntimes_sum. apply sum_ext; intros k _. apply IH.
Qed.

Lemma msum_sum d N m (f : nat -> multi_index d -> K) :
  msum d N (fun a => sum (fun i => f i a) m) == sum (fun i => msum d N (f i)) m.
Proof.
  induction m as [|m IH]; [apply msum_zero; reflexivity|].
  rewrite sum_S, <- IH, msum_plus. apply msum_ext; intros a. rewrite sum_S. reflexivity.
Qed.

Lemma msum_0 d f : msum d 0 f == f (mi0 d).
Proof.
  revert f; induction d as [|d IH]; intros f; [destruct (mi0 0); reflexivity|].
  simpl. rewrite sum_1. apply IH.
Qed.

Lemma msum_trunc d N k f : (forall a, (k < mi_degree d a)%nat -> f a == 0) -> (k <= N)%nat ->
  msum d N f == msum d k f.
Proof.
  revert N k f; induction d as [|d IH]; intros N k f Hf Hk; [reflexivity|]. simpl.
  rewrite (sum_fin _ (S k)); [|intros j Hj; apply msum_zero; intros b; apply Hf; simpl; lia|lia].
  apply sum_ext; intros j Hj. apply IH; [intros b Hb; apply Hf; simpl; lia|lia].
Qed.

Lemma msum_shift d i N f : (i < d)%nat -> (forall a, mi_coord d i a = 0%nat -> f a == 0) ->
  msum d (S N) f == msum d N (fun b => f (mi_add d b (mi_unit d i))).
Proof.
  revert i N f; induction d as [|d IH]; intros i N f Hi Hf; [lia|].
  destruct i as [|i]; simpl.
  - rewrite sum_S_fun, (msum_zero _ _ (fun b => f (0%nat, b))) by (intros b; apply Hf; reflexivity).
    rewrite addC, add0.
    apply sum_ext; intros k _. apply msum_ext; intros b. rewrite mi_add0, Nat.add_1_r. reflexivity.
  - rewrite sum_S, Nat.sub_diag, msum_0, (Hf (S N, mi0 d)), add0 by (simpl; apply mi_coord0).
    apply sum_ext; intros k Hk. change (msum d (S N - k) (fun b => f (k, b)) == msum d (N - k) (fun b => f ((k + 0)%nat, mi_add d b (mi_unit d i)))).
    replace (S N - k)%nat with (S (N - k)) by lia.
    rewrite (IH i (N - k)%nat); [|lia|intros b Hb; apply Hf, Hb].
    apply msum_ext; intros b. rewrite Nat.add_0_r. reflexivity.
Qed.

End DividedPowers.

Section Composition.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Context {d : nat}.
Abbreviation P := H[multi_index d, K].
Abbreviation T := H[nat, K].
Add Ring TRingComp : (ComSemiRingTheory (A := T)).
Variable y : nat -> T.

(* (g o y)_n is the sum of g_a (y^[a])_n over |a| <= n *)
Definition hcomp (g : H[multi_index d, K]) : H[nat, K] :=
  fun n => msum d n (fun a => g a * mdpow d y a n).

Definition chain_rule (phi : P -> T) : Prop :=
  (forall g, phi g 0%nat == g idx0) /\
  (forall g n, phi g (S n) == sum (fun i => hurwitz_mul (phi (pdiff i g)) (pdiff 0 (y i)) n) d).

Lemma pdiff_coeff i (g : P) b : (i < d)%nat -> pdiff i g b == g (mi_add d b (mi_unit d i)).
Proof.
  intros Hi. change (hurwitz_pdiff i g b == g (mi_add d b (mi_unit d i))). unfold hurwitz_pdiff.
  cbn [idx_dim multi_index_IndexSet]. destruct (Nat.ltb_spec i d); [reflexivity|lia].
Qed.

Lemma hcomp_chain_rule : chain_rule hcomp.
Proof.
  split.
  - intros g. unfold hcomp. rewrite msum_0, (mdpow_zero d y 0%nat). change (g (mi0 d) * (1 : T) 0%nat == g (mi0 d)).
    unfold one; cbn [hurwitz_rawRing]. destruct (idx_eq_dec _ _) as [_|C]; [ring|contradiction C; reflexivity].
  - intros g n.
    transitivity (msum d (S n) (fun a => sum (fun i => g a *
       (if Nat.eqb (mi_coord d i a) 0 then 0 else (mdpow d y (mi_dec d i a) * pdiff 0 (y i)) n)) d)).
    { unfold hcomp. apply msum_ext. intros a. rewrite <- sum_mult, <- pdiff0_nat.
      rewrite (mdpow_pdiff d y a n), hurwitz_sum_at.
      apply mul_proper; [reflexivity|]. apply sum_ext; intros i _. destruct (Nat.eqb _ 0); reflexivity. }
    rewrite msum_sum. apply sum_ext; intros i Hi.
    rewrite msum_shift; [|exact Hi|intros a Ha; rewrite Ha; simpl; ring].
    change (hurwitz_mul (hcomp (pdiff i g)) (pdiff 0 (y i)) n) with ((hcomp (pdiff i g) * pdiff 0 (y i)) n).
    rewrite hurwitz_mul_nat.
    transitivity (msum d n (fun b => g (mi_add d b (mi_unit d i)) * (mdpow d y b * pdiff 0 (y i)) n)).
    { apply msum_ext; intros b. rewrite mi_coord_add_unit, mi_dec_add_unit by exact Hi. reflexivity. }
    transitivity (sum (fun k => msum d n (fun b =>
       ntimes (binomial n k) (g (mi_add d b (mi_unit d i)) * mdpow d y b k * pdiff 0 (y i) (n - k)%nat))) (S n)).
    { rewrite <- msum_sum. apply msum_ext; intros b. rewrite hurwitz_mul_nat, sum_mult.
      apply sum_ext; intros k _. rewrite !ntimes_mult. ring. }
    apply sum_ext; intros k Hk. unfold hcomp.
    rewrite <- msum_ntimes. apply ntimes_proper.
    rewrite (msum_ext _ _ (fun a => pdiff i g a * mdpow d y a k) (fun b => g (mi_add d b (mi_unit d i)) * mdpow d y b k))
      by (intros b; rewrite pdiff_coeff by exact Hi; reflexivity).
    rewrite <- (msum_trunc d n k); [|intros b Hb; rewrite mdpow_low by exact Hb; ring|lia].
    rewrite mulC, msum_mult. apply msum_ext; intros b. ring.
Qed.

Lemma chain_rule_unique phi psi :
  chain_rule phi ->
  chain_rule psi ->
  forall g, phi g == psi g.
Proof.
  intros [P0 PS] [Q0 QS].
  assert (A : forall n k g, (k <= n)%nat -> phi g k == psi g k).
  { induction n as [|n IH]; intros k g Hk.
    - replace k with 0%nat by lia. rewrite P0, Q0. reflexivity.
    - destruct k as [|k]; [rewrite P0, Q0; reflexivity|].
      rewrite PS, QS. apply sum_ext; intros i _. apply hurwitz_mul_upto; [|reflexivity].
      intros j Hj. apply IH; lia. }
  intros g n. exact (A n n g (le_n n)).
Qed.
Lemma hcomp_proper g g' : g == g' -> hcomp g == hcomp g'.
Proof. intros E n. apply msum_ext; intros a. rewrite (E a). reflexivity. Qed.

Lemma hurwitz_mul_zero_l (g : T) n : hurwitz_mul 0 g n == 0.
Proof. unfold hurwitz_mul. apply wsum_zero; intros b c. simpl. ring. Qed.

Lemma hcomp_zero : hcomp 0 == 0.
Proof. intros n. apply msum_zero; intros a. change (0 * mdpow d y a n == 0). ring. Qed.

Lemma hcomp_one : hcomp 1 == 1.
Proof.
  intros [|k].
  - rewrite (proj1 hcomp_chain_rule). change (hurwitz_const (1 : P) == hhead (1 : T)).
    rewrite (hom_one (f := hurwitz_const)), (hom_one (f := hhead)). reflexivity.
  - rewrite (proj2 hcomp_chain_rule).
    transitivity (0 : K).
    + apply sum_zero; intros i _.
      rewrite (hurwitz_mul_upto _ 0 _ (pdiff 0 (y i)) k); [apply hurwitz_mul_zero_l| |reflexivity].
      intros j _. rewrite (hcomp_proper _ _ (pdiff_one (A := P) i) j). apply hcomp_zero.
    + rewrite <- pdiff0_nat. pose proof (pdiff_one (A := T) 0%nat) as O. specialize (O k).
      symmetry. exact O.
Qed.

Lemma hcomp_var_S i n : (i < d)%nat -> hcomp (hurwitz_var i) (S n) == y i (S n).
Proof.
  intros Hi. rewrite (proj2 hcomp_chain_rule). rewrite (sum_single _ i); [|exact Hi|].
    + rewrite (hurwitz_mul_upto _ 1 _ (pdiff 0 (y i)) n).
      * pose proof (mul1 (pdiff 0 (y i))) as M. pose proof (mulC (1 : T) (pdiff 0 (y i))) as C.
        specialize (M n). specialize (C n). rewrite C, M. apply pdiff0_nat.
      * intros j _.
        assert (HS : pdiff i (hurwitz_var (J := multi_index d) (K := K) i) == 1)
          by (apply hurwitz_var_pdiff_same; exact Hi).
        rewrite (hcomp_proper _ _ HS j). apply hcomp_one.
      * reflexivity.
    + intros j _ N.
      rewrite (hurwitz_mul_upto _ 0 _ (pdiff 0 (y j)) n); [apply hurwitz_mul_zero_l| |reflexivity].
      intros k _. rewrite (hcomp_proper _ _ (hurwitz_var_pdiff_other (J := multi_index d) (K := K) i j N) k). apply hcomp_zero.
Qed.

Lemma hcomp_var i : (i < d)%nat -> y i 0%nat == 0 -> hcomp (hurwitz_var i) == y i.
Proof.
  intros Hi Y0 [|n]; [|apply hcomp_var_S, Hi].
  rewrite (proj1 hcomp_chain_rule), Y0. exact (hurwitz_var_const (J := multi_index d) (K := K) i Hi).
Qed.

Lemma hcomp_add g h : hcomp (g + h) == hcomp g + hcomp h.
Proof.
  intros n. change (msum d n (fun a => (g a + h a) * mdpow d y a n) == hcomp g n + hcomp h n).
  unfold hcomp. rewrite msum_plus. apply msum_ext; intros a. ring.
Qed.

Lemma hcomp_deriv g : pdiff 0 (hcomp g) == sum (fun i => hcomp (pdiff i g) * pdiff 0 (y i)) d.
Proof.
  intros n. rewrite pdiff0_nat, (proj2 hcomp_chain_rule), hurwitz_sum_at. reflexivity.
Qed.

Lemma hcomp_mul g h : hcomp (g * h) == hcomp g * hcomp h.
Proof.
  revert g h.
  assert (A : forall n k g h, (k <= n)%nat -> hcomp (g * h) k == (hcomp g * hcomp h) k).
  { induction n as [|n IH]; intros k g h Hk.
    1,2: destruct k as [|k].
    1,3: rewrite (proj1 hcomp_chain_rule); change (hurwitz_const (g * h) == hhead (hcomp g * hcomp h));
         rewrite (hom_mul (f := hurwitz_const)), (hom_mul (f := hhead));
         change (g idx0 * h idx0 == hcomp g 0%nat * hcomp h 0%nat); rewrite !(proj1 hcomp_chain_rule); reflexivity.
    1: lia.
    rewrite (proj2 hcomp_chain_rule), <- pdiff0_nat.
    transitivity ((sum (fun i => (hcomp h * hcomp (pdiff i g) + hcomp g * hcomp (pdiff i h)) * pdiff 0 (y i)) d) k).
    - rewrite hurwitz_sum_at. apply sum_ext; intros i _.
      apply hurwitz_mul_upto; [|reflexivity]. intros j Hj.
      rewrite (hcomp_proper _ _ (pdiff_mult i g h) j), (hcomp_add _ _ j).
      change (hcomp (h * pdiff i g) j + hcomp (g * pdiff i h) j
              == (hcomp h * hcomp (pdiff i g)) j + (hcomp g * hcomp (pdiff i h)) j).
      rewrite !IH by lia. reflexivity.
    - assert (S : sum (fun i => (hcomp h * hcomp (pdiff i g) + hcomp g * hcomp (pdiff i h)) * pdiff 0 (y i)) d
                  == pdiff 0 (hcomp g * hcomp h)).
      { rewrite pdiff_mult, !hcomp_deriv, !sum_mult, sum_plus. apply sum_ext; intros i _. ring. }
      exact (S k). }
  intros g h n. exact (A n n g h (le_n n)).
Qed.

#[global] Instance hcomp_hom : SemiRingHom hcomp.
Proof.
  split; [intros g g' E; apply hcomp_proper, E|apply hcomp_zero|apply hcomp_one|apply hcomp_add|apply hcomp_mul].
Qed.
End Composition.

(** * The formal solution as a composition *)
Section PowerSeriesIVP.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing2 : (ComSemiRingTheory (A := K)).
Context {d : nat}.
Abbreviation P := H[multi_index d, K].
Variable F : P^d.

Local Abbreviation tau := (taylor_map (lie_deriv F) hurwitz_const).

Definition formal_solution_comp (i : nat) : H[nat, K] := tau (hurwitz_var i).

Theorem taylor_map_comp (g : P) : tau g == hcomp formal_solution_comp g.
Proof.
  destruct (proj1 (power_series_ode_formal_solution F)) as [Hhom Hd Hh].
  apply (chain_rule_unique formal_solution_comp); [|apply hcomp_chain_rule]. split.
  - intros h. reflexivity.
  - intros h n. pose proof (Hd h) as E. specialize (E n). rewrite pdiff0_nat in E. rewrite <- E.
    change (lie_deriv F h) with (sum (fun i => F\_i * pdiff i h) d).
    pose proof (hom_sum tau (fun i => F\_i * pdiff i h) d) as S. specialize (S n).
    rewrite S, hurwitz_sum_at.
    apply sum_ext; intros i Hi.
    pose proof (hom_mul (f := tau) (F\_i) (pdiff i h)) as M. specialize (M n). rewrite M.
    change (hurwitz_mul (tau (F\_i)) (tau (pdiff i h)) n ==
            hurwitz_mul (tau (pdiff i h)) (pdiff 0 (formal_solution_comp i)) n).
    pose proof (hurwitz_mulC (tau (F\_i)) (tau (pdiff i h))) as C2. specialize (C2 n).
    rewrite C2. apply hurwitz_mul_upto; [reflexivity|].
    intros k _. unfold formal_solution_comp.
    destruct (power_series_solution_component F i Hi) as [C _]. specialize (C k). rewrite C. reflexivity.
Qed.

Theorem power_series_formal_ivp i : (i < d)%nat ->
  pdiff 0 (formal_solution_comp i) == hcomp formal_solution_comp (F\_i)
  /\ hhead (formal_solution_comp i) == 0.
Proof.
  intros Hi. destruct (power_series_solution_component F i Hi) as [C H0]. split; [|exact H0].
  unfold formal_solution_comp. rewrite C. apply taylor_map_comp.
Qed.
End PowerSeriesIVP.

Lemma hcomp_pdiff_ext {K : Type} `{SemiRing (A := K)} {d : nat} (y z : nat -> H[nat, K]) (g : H[multi_index d, K]) :
  (forall i, (i < d)%nat -> pdiff 0 (y i) == pdiff 0 (z i)) -> hcomp y g == hcomp z g.
Proof.
  intros Hyz. revert g. apply (chain_rule_unique y); [apply hcomp_chain_rule|]. split.
  - intros g. apply (proj1 (hcomp_chain_rule z)).
  - intros g n. rewrite (proj2 (hcomp_chain_rule z)). apply sum_ext; intros i Hi.
    apply hurwitz_mul_upto; [reflexivity|]. intros k _. symmetry. apply (Hyz i Hi k).
Qed.
