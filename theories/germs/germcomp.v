(*
   Composition of germs, and evaluation of compositions and derivatives

   Definitions:
     germ_comp == the composition of a germ g with germs y_j in one variable, bounded by
         at most the radius of g
     time_eval g t == the value of a germ in one variable at a time t, constant outside
         its domain

   Main results:
     comp_l1_bounded : the norm of the composition is at most the norm of g
     comp_eval, germ_eval_comp : (g o y)(t) = g(y_1(t), ..., y_d(t))
     germ_partial_tterm : in one variable the partial sums are those of the usual power
         series
     germ_eval_derivative_on, germ_eval_derivative : the germ of the derivative
         evaluates to the derivative
*)
From Stdlib Require Import Qminmax ZArith QArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz formalsolution hurwitzcomp.
Require Import polyivp normedspace derivative powerseries germ.
Import ListNotations.

(** * The norm of a composition *)
Lemma mi_coord_add d j (a b : multi_index d) :
  mi_coord d j (mi_add d a b) = (mi_coord d j a + mi_coord d j b)%nat.
Proof.
  revert j; induction d as [|d IH]; intros j; [reflexivity|].
  destruct a as [n a], b as [m b], j as [|j]; simpl; [reflexivity|apply IH].
Qed.

Lemma mi_sub_unit d i (a : multi_index d) : (i < d)%nat -> (1 <= mi_coord d i a)%nat ->
  exists b, a = mi_add d b (mi_unit d i).
Proof.
  revert i; induction d as [|d IH]; intros i Hi Hc; [lia|].
  destruct a as [n a], i as [|i]; simpl in Hc.
  - exists ((n - 1)%nat, a). simpl. rewrite mi_add0. f_equal. lia.
  - destruct (IH a i ltac:(lia) Hc) as [b Eb]. exists (n, b). simpl. rewrite <- Eb. f_equal. lia.
Qed.

Local Open Scope algebra_scope.
Section Monomials.
Context {J : Type} `{IndexSet J}.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Add Ring HRing : (ComSemiRingTheory (A := H[J, K])).
Local Notation d := (idx_dim (J := J)).

Lemma idx_add_unit_inj j a b : (j < d)%nat -> idx_add a (idx_unit j) = idx_add b (idx_unit j) -> a = b.
Proof.
  intros Hj E. apply to_mi_inj. apply (mi_add_unit_inj d j); [exact Hj|].
  apply (f_equal to_mi) in E. rewrite !to_mi_add, !to_mi_unit in E. exact E.
Qed.

Lemma idx_coord_add_unit j i a : (i < d)%nat ->
  idx_coord j (idx_add a (idx_unit i)) = (idx_coord j a + (if Nat.eq_dec j i then 1 else 0))%nat.
Proof.
  intros Hi. unfold idx_coord. rewrite to_mi_add, to_mi_unit, mi_coord_add.
  destruct (Nat.eq_dec j i) as [->|N].
  - rewrite mi_coord_unit_same by exact Hi. reflexivity.
  - rewrite mi_coord_unit_other by exact N. reflexivity.
Qed.

Lemma idx_sub_unit j a : (j < d)%nat -> (1 <= idx_coord j a)%nat -> exists b, a = idx_add b (idx_unit j).
Proof.
  intros Hj Hc. destruct (mi_sub_unit d j (to_mi a) Hj Hc) as [b Eb].
  exists (of_mi b). apply to_mi_inj. rewrite to_mi_add, to_mi_unit, to_of_mi. exact Eb.
Qed.

Lemma idx_add_unit_neq0 j a : (j < d)%nat -> idx_add a (idx_unit j) <> idx0.
Proof.
  intros Hj E. apply (f_equal degree) in E. rewrite degree_add_unit, degree_idx0 in E by exact Hj. lia.
Qed.

Lemma hurwitz_ext_pdiff (h k : H[J, K]) : h idx0 == k idx0 ->
  (forall j, (j < d)%nat -> pdiff j h == pdiff j k) -> h == k.
Proof.
  intros Hz Hd a. destruct (Nat.eq_dec (degree a) 0) as [D|D].
  - assert (a = idx0) as ->; [|exact Hz].
    apply to_mi_inj. unfold idx0. rewrite to_of_mi. apply mi_degree0_eq, D.
  - destruct (mi_pred d (to_mi a) D) as [j [b [Hj Eb]]].
    assert (a = idx_add (of_mi b) (idx_unit j)) as ->.
    { apply to_mi_inj. rewrite to_mi_add, to_mi_unit, to_of_mi. exact Eb. }
    pose proof (Hd j Hj (of_mi b)) as E.
    change (equiv (hurwitz_pdiff j h (of_mi b)) (hurwitz_pdiff j k (of_mi b))) in E.
    unfold hurwitz_pdiff in E. replace (Nat.ltb j d) with true in E by (symmetry; apply Nat.ltb_lt, Hj).
    exact E.
Qed.

Definition mono (a : J) (c : K) : H[J, K] := fun b => if idx_eq_dec b a then c else 0.

Lemma mono_proper a c c' : c == c' -> mono a c == mono a c'.
Proof. intros E b. unfold mono. destruct (idx_eq_dec b a); [exact E|reflexivity]. Qed.

Lemma mono_add a c c' : mono a c + mono a c' == mono a (c + c').
Proof.
  intros b. change (equiv (mono a c b + mono a c' b) (mono a (c + c') b)). unfold mono.
  destruct (idx_eq_dec b a); ring.
Qed.

Lemma pdiff_mono_shift j b c : (j < d)%nat -> pdiff j (mono (idx_add b (idx_unit j)) c) == mono b c.
Proof.
  intros Hj a. change (equiv (hurwitz_pdiff j (mono (idx_add b (idx_unit j)) c) a) (mono b c a)).
  unfold hurwitz_pdiff, mono. replace (Nat.ltb j d) with true by (symmetry; apply Nat.ltb_lt, Hj).
  destruct (idx_eq_dec (idx_add a (idx_unit j)) (idx_add b (idx_unit j))) as [E|E];
    destruct (idx_eq_dec a b) as [E'|E']; try reflexivity; exfalso.
  - exact (E' (idx_add_unit_inj j a b Hj E)).
  - apply E. rewrite E'. reflexivity.
Qed.

Lemma pdiff_mono_zero j b c : idx_coord j b = 0%nat -> pdiff j (mono b c) == 0.
Proof.
  intros Hc a. change (equiv (hurwitz_pdiff j (mono b c) a) (0)).
  unfold hurwitz_pdiff, mono. destruct (Nat.ltb j d) eqn:L; [|reflexivity].
  destruct (idx_eq_dec (idx_add a (idx_unit j)) b) as [E|_]; [exfalso|reflexivity].
  subst b. rewrite idx_coord_add_unit in Hc by (apply Nat.ltb_lt, L). destruct (Nat.eq_dec j j); lia.
Qed.

Lemma var_mul_mono i b c : (i < d)%nat ->
  hurwitz_var i * mono b c == mono (idx_add b (idx_unit i)) (ntimes (S (idx_coord i b)) c).
Proof.
  intros Hi. remember (degree b) as n eqn:Hn. revert b c Hn.
  induction n as [|n IH]; intros b c Hn; apply hurwitz_ext_pdiff.
  1, 3: change (equiv (hurwitz_const (hurwitz_var i * mono b c)) (mono (idx_add b (idx_unit i)) (ntimes (S (idx_coord i b)) c) idx0));
        rewrite hom_mul, hurwitz_var_const by exact Hi; unfold mono;
        destruct (idx_eq_dec idx0 (idx_add b (idx_unit i))) as [E|_];
        [exfalso; exact (idx_add_unit_neq0 i b Hi (eq_sym E))|ring].
  all: intros j Hj; rewrite pdiff_mult.
  -
    assert (Hb0 : forall k, idx_coord k b = 0%nat).
    { intros k. unfold idx_coord. assert (to_mi b = mi0 d) as -> by (apply mi_degree0_eq; symmetry; exact Hn).
      apply mi_coord0. }
    rewrite (pdiff_mono_zero j b c (Hb0 j)). rewrite Hb0.
    destruct (Nat.eq_dec j i) as [->|N].
    + rewrite hurwitz_var_pdiff_same, pdiff_mono_shift by exact Hi.
      transitivity (mono b c); [ring|apply mono_proper; simpl; ring].
    + rewrite hurwitz_var_pdiff_other by exact N.
      rewrite pdiff_mono_zero; [ring|]. rewrite idx_coord_add_unit, Hb0 by exact Hi. destruct (Nat.eq_dec j i); [lia|reflexivity].
  - destruct (Nat.eq_dec (idx_coord j b) 0) as [Z|Z].
    + rewrite (pdiff_mono_zero j b c Z).
      destruct (Nat.eq_dec j i) as [->|N].
      * rewrite hurwitz_var_pdiff_same, pdiff_mono_shift, Z by exact Hi.
        transitivity (mono b c); [ring|apply mono_proper; simpl; ring].
      * rewrite hurwitz_var_pdiff_other by exact N.
        rewrite pdiff_mono_zero; [ring|]. rewrite idx_coord_add_unit, Z by exact Hi. destruct (Nat.eq_dec j i); [lia|reflexivity].
    + destruct (idx_sub_unit j b Hj ltac:(lia)) as [b' ->].
      rewrite pdiff_mono_shift by exact Hj.
      assert (Hd' : n = degree b') by (rewrite degree_add_unit in Hn by exact Hj; lia).
      rewrite (IH b' c Hd').
      destruct (Nat.eq_dec j i) as [->|N].
      * rewrite hurwitz_var_pdiff_same, pdiff_mono_shift by exact Hi.
        rewrite (idx_coord_add_unit i i b') by exact Hi. destruct (Nat.eq_dec i i) as [_|C]; [|contradiction].
        replace (idx_coord i b' + 1)%nat with (S (idx_coord i b')) by lia.
        setoid_replace (mono (idx_add b' (idx_unit i)) c * 1) with (mono (idx_add b' (idx_unit i)) c) by ring.
        rewrite mono_add. apply mono_proper. simpl. ring.
      * rewrite hurwitz_var_pdiff_other by exact N.
        assert (Eidx : idx_add (idx_add b' (idx_unit j)) (idx_unit i) = idx_add (idx_add b' (idx_unit i)) (idx_unit j)).
        { apply to_mi_inj. rewrite !to_mi_add, !to_mi_unit, !mi_add_assoc, (mi_add_comm d (mi_unit d j)). reflexivity. }
        rewrite Eidx, pdiff_mono_shift by exact Hj.
        rewrite (idx_coord_add_unit i j b') by exact Hj. destruct (Nat.eq_dec i j) as [C|_]; [lia|].
        rewrite Nat.add_0_r. ring.
Qed.
End Monomials.

Section TimeValue.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing2: (ComRingTheory (A := R)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.

Lemma germ_partial_tterm (g : germ (J := nat) (E := E)) (t : K) N :
  germ_partial g (time_point t) N == vsum (tterm (germ_coeffs g) t) N.
Proof.
  unfold germ_partial, vsum; induction (seq 0 N) as [|n l IH]; [reflexivity|].
  cbn [vsum_list]; rewrite IH; apply vadd_proper; [|reflexivity].
  unfold germ_block, germ_term, tterm; rewrite nat_of_degree; cbn [vsum_list].
  rewrite vadd0. cbn [to_mi nat_IndexSet idx_dim act_mono fst snd].
  unfold time_point; rewrite tuple_nth_cons_hd.
  apply vscale_proper; [rewrite inv_idx_fact_nat, invfact_Q; reflexivity|reflexivity].
Qed.

Lemma inv2_small (M eps : Q) : (0 <= M)%Q -> (0 < eps)%Q ->
  exists N0, forall N, (N0 <= N)%nat -> npow inv2 N * inject_Q M <= (inject_Q eps : R).
Proof.
  intros M0 He. assert (He' : (0 < eps / (M + 1))%Q) by (apply Qlt_shift_div_l; lra).
  destruct (qhalf_small _ He') as [N0 HN]. exists N0. intros N HNN. specialize (HN N HNN).
  rewrite npow_inv2_qhalf, <- archimedean.Qmult. apply archimedean.Qle.
  assert (E1 : (eps / (M + 1) * (M + 1) == eps)%Q) by (field; lra).
  set (u := (eps / (M + 1))%Q) in *. clearbody u. nra.
Qed.

Lemma germ_partial_converges {J : Type} `{IndexSet J} (g : germ (J := J) (E := E)) (x : K ^ idx_dim) Hx :
  vconverges_to (germ_partial g x) (germ_eval g x Hx).
Proof.
  intros eps He. destruct (inv2_small (germ_bound g) eps (germ_bound_nonneg g) He) as [N0 HN].
  exists N0. intros N HN'. apply (le_trans _ _ _ (germ_eval_spec g x Hx N)). apply HN, HN'.
Qed.

Lemma germ_eval_time_proper (g : germ (J := nat) (E := E)) (t1 t2 : K) H1 H2 :
  t1 == t2 -> germ_eval g (time_point t1) H1 == germ_eval g (time_point t2) H2.
Proof. intros Et. apply germ_eval_ext; [reflexivity|]. intros [|i] Hi; [exact Et|cbn in Hi; lia]. Qed.
End TimeValue.

Section WeightedMonomials.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingW: (ComRingTheory (A := R)).
Context {J : Type} `{IndexSet J}.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Lemma weighted_sum_zero (f : J -> E) rr L : (forall a, In a L -> f a == 0) -> weighted_sum f rr L == 0.
Proof.
  induction L as [|a L IH]; intros Z; [reflexivity|]. simpl.
  rewrite IH by (intros; apply Z; right; auto). rewrite (Z a (or_introl eq_refl)), alg_zero, norm_vzero. ring.
Qed.

Lemma weighted_sum_mono (a : J) e rr L : (0 <= rr)%Q -> NoDup L ->
  weighted_sum (mono a e) rr L <= `|e| * inject_Q (hurwitz_weight rr a).
Proof.
  intros R0. assert (W0 : 0 <= `|e| * inject_Q (hurwitz_weight rr a))
    by (apply mul_pos_pos; [apply norm_nonneg|apply inject_Q_nonneg, hurwitz_weight_nonneg, R0]).
  induction L as [|b L IH]; intros ND; [exact W0|]. inversion ND as [|? ? NI ND']; subst. simpl.
  unfold mono at 1. destruct (idx_eq_dec b a) as [->|N].
  - rewrite weighted_sum_zero.
    + rewrite add0. apply le_refl.
    + intros x Hx. unfold mono. destruct (idx_eq_dec x a) as [->|_]; [contradiction|reflexivity].
  - rewrite alg_zero, norm_vzero. setoid_replace (0 * inject_Q (hurwitz_weight rr b) + weighted_sum (mono a e) rr L)
      with (weighted_sum (mono a e) rr L) by ring. apply IH, ND'.
Qed.

Lemma hurwitz_weight_idx0 r : (hurwitz_weight r (idx0 (J := J)) == 1)%Q.
Proof. unfold hurwitz_weight. rewrite degree_idx0, fact_idx0. reflexivity. Qed.

Lemma weighted_sum_ext_in (c c' : J -> E) r L : (forall a, In a L -> c a == c' a) ->
  weighted_sum c r L == weighted_sum c' r L.
Proof.
  induction L as [|a L IH]; intros Ec; [reflexivity|]. simpl.
  rewrite (Ec a (or_introl eq_refl)), IH by (intros; apply Ec; right; auto). reflexivity.
Qed.
End WeightedMonomials.

Section TimeBounds.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingTB: (ComRingTheory (A := R)).
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

Definition preds (L : list nat) : list nat := flat_map (fun n => match n with O => [] | S k => [k] end) L.

Lemma in_preds k L : In k (preds L) <-> In (S k) L.
Proof.
  unfold preds. rewrite in_flat_map. split.
  - intros [n [Hn Hk]]. destruct n as [|n]; [destruct Hk|]. destruct Hk as [<-|[]]. exact Hn.
  - intros Hk. exists (S k). split; [exact Hk|left; reflexivity].
Qed.

Lemma preds_nodup L : NoDup L -> NoDup (preds L).
Proof.
  induction L as [|a L IH]; intros ND; [constructor|]. inversion ND as [|? ? NI ND']; subst.
  destruct a as [|k]; [exact (IH ND')|]. change (preds (S k :: L)) with (k :: preds L).
  constructor; [rewrite in_preds; exact NI|exact (IH ND')].
Qed.

Lemma weight_succ_le s k : (0 <= s)%Q -> (hurwitz_weight s (J := nat) (S k) <= s * hurwitz_weight s (J := nat) k)%Q.
Proof.
  intros S0. unfold hurwitz_weight. rewrite !nat_degree, !nat_fact, !Qpower_qpow.
  change (qpow s (S k)) with (s * qpow s k)%Q. change (fact (S k)) with (S k * fact k)%nat.
  rewrite Nat2Z.inj_mul, inject_Z_mult.
  assert (Hf : (0 < inject_Z (Z.of_nat (fact k)))%Q) by (unfold QArith_base.Qlt; simpl; pose proof (lt_O_fact k); lia).
  assert (Hc : (1 <= inject_Z (Z.of_nat (S k)))%Q) by (unfold QArith_base.Qle; simpl; lia).
  pose proof (qpow_nonneg s k S0) as P0.
  set (f := inject_Z (Z.of_nat (fact k))) in *. set (c := inject_Z (Z.of_nat (S k))) in *.
  apply Qle_shift_div_r; [apply Qmult_lt_0_compat; lra|].
  assert (X0 : (0 <= s * qpow s k)%Q) by (apply Qmult_le_0_compat; assumption).
  apply (Qle_trans _ (s * qpow s k * c)); [nra|].
  apply Qle_lteq; right. field. lra.
Qed.

Lemma weighted_sum_integral (c : H[nat, E]) s L : (0 <= s)%Q -> c 0%nat == 0 -> NoDup L ->
  weighted_sum c s L <= inject_Q s * weighted_sum (pdiff 0 c) s (preds L).
Proof.
  intros S0 C0. induction L as [|a L IH]; intros ND.
  - simpl. setoid_replace (inject_Q s * 0) with (0 : R) by ring. apply le_refl.
  - inversion ND as [|? ? NI ND']; subst. destruct a as [|k].
    + change (preds (0 :: L)) with (preds L). simpl weighted_sum. rewrite C0, alg_zero, norm_vzero.
      setoid_replace (0 * inject_Q (hurwitz_weight s 0%nat) + weighted_sum c s L) with (weighted_sum c s L) by ring.
      exact (IH ND').
    + change (preds (S k :: L)) with (k :: preds L). simpl weighted_sum.
      rewrite (pdiff0_nat c k).
      setoid_replace (inject_Q s * (`|c (S k)| * inject_Q (hurwitz_weight s k) + weighted_sum (pdiff 0 c) s (preds L)))
        with (`|c (S k)| * (inject_Q s * inject_Q (hurwitz_weight s k)) + inject_Q s * weighted_sum (pdiff 0 c) s (preds L))
        by ring.
      apply le_le_plus_le; [|exact (IH ND')].
      apply mul_le_compat_pos; [apply norm_nonneg|]. rewrite <- archimedean.Qmult. apply archimedean.Qle.
      apply weight_succ_le, S0.
Qed.

Lemma l1_bounded_integral (c : H[nat, E]) s K : (0 <= s)%Q -> c 0%nat == 0 ->
  l1_bounded (pdiff 0 c) s K -> l1_bounded c s (s * K).
Proof.
  intros S0 C0 Hc L HL. eapply le_trans; [exact (weighted_sum_integral c s L S0 C0 HL)|].
  rewrite archimedean.Qmult. apply mul_le_compat_pos; [apply inject_Q_nonneg, S0|apply Hc, preds_nodup, HL].
Qed.

End TimeBounds.

(** * Monomials and truncations *)
Section MonomialValues.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing3: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERing3 : (ComSemiRingTheory (A := E)).
Context {d : nat}.
Local Abbreviation P := H[multi_index d, E].
Add Ring PRing3 : (ComSemiRingTheory (A := P)).

Lemma act_pow_mul_l (x z y : E) k : act_pow x k (mul z y) == mul z (act_pow x k y).
Proof. rewrite (mulC z y), act_pow_mul. apply mulC. Qed.

Lemma act_mono_add_unit e (f : nat -> E) (b : multi_index e) i y : (i < e)%nat ->
  act_mono e f (mi_add e b (mi_unit e i)) y == mul (f i) (act_mono e f b y).
Proof.
  revert f i; induction e as [|e IH]; intros f i Hi; [lia|].
  destruct b as [n b], i as [|i]; simpl.
  - rewrite mi_add0. replace (n + 1)%nat with (S n) by lia. simpl. reflexivity.
  - rewrite Nat.add_0_r. rewrite (act_pow_proper _ _ _ _ (IH b (fun j => f (S j)) i ltac:(lia))).
    apply act_pow_mul_l.
Qed.

Lemma inv_idx_fact0 : inv_idx_fact (J := multi_index d) idx0 == (1 : R).
Proof.
  unfold inv_idx_fact, idx_fact. cbn [to_mi multi_index_IndexSet idx0 of_mi]. unfold idx0.
  cbn [of_mi multi_index_IndexSet idx_dim]. rewrite mi_fact0. apply Q1.
Qed.

Lemma inv_nat_cancel k : (0 < k)%nat -> ntimes k (1 : R) * inject_Q (/ inject_Z (Z.of_nat k)) == 1.
Proof.
  intros Hk. rewrite ntimes_spec, mul1, embNatQ, <- archimedean.Qmult, <- Q1. apply injectQ_proper.
  apply Qmult_inv_r. intro C. unfold Qeq in C. simpl in C. lia.
Qed.

Lemma mono_split (b : multi_index d) i e : (i < d)%nat ->
  mono (mi_add d b (mi_unit d i)) e
  == hurwitz_var i * mono b (inject_Q (/ inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b)))) *: e)%V.
Proof.
  intros Hi. symmetry. etransitivity; [apply var_mul_mono, Hi|]. apply mono_proper.
  rewrite ntimes_vscale, <- vscale_mul, inv_nat_cancel by lia. apply vscale1.
Qed.

Lemma inv_idx_fact_add_unit (b : multi_index d) i : (i < d)%nat ->
  inv_idx_fact (J := multi_index d) (mi_add d b (mi_unit d i))
  == inv_idx_fact b * inject_Q (/ inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b)))).
Proof.
  intros Hi. unfold inv_idx_fact, idx_fact, idx_coord. cbn [to_mi multi_index_IndexSet].
  rewrite mi_fact_add_unit by exact Hi. rewrite <- archimedean.Qmult. apply injectQ_proper.
  rewrite Nat2Z.inj_mul, inject_Z_mult, Qinv_mult_distr. reflexivity.
Qed.

Definition trunc (c : P) (L : list (multi_index d)) : P := fold_right (fun a h => mono a (c a) + h) 0 L.

Lemma trunc_at c L b : NoDup L -> trunc c L b == if in_dec (mi_eq_dec d) b L then c b else 0.
Proof.
  induction L as [|a L IH]; intros ND; [reflexivity|]. inversion ND as [|? ? NI ND']; subst.
  change (trunc c (a :: L) b) with (mono a (c a) b + trunc c L b). rewrite (IH ND'). unfold mono.
  destruct (in_dec (mi_eq_dec d) b (a :: L)) as [I'|I'];
    destruct (in_dec (mi_eq_dec d) b L) as [J'|J']; destruct (idx_eq_dec b a) as [E'|E'].
  - subst b. contradiction.
  - ring.
  - subst b. ring.
  - destruct I' as [C|C]; [exfalso; apply E'; symmetry; exact C|contradiction].
  - exfalso. apply I'. right. exact J'.
  - exfalso. apply I'. right. exact J'.
  - exfalso. apply I'. left. symmetry. exact E'.
  - ring.
Qed.

Definition low_indices (N : nat) : list (multi_index d) := flat_map (of_degree (J := multi_index d)) (seq 0 N).

Definition high_part (c : P) (N : nat) : P := fun b => if Nat.ltb (mi_degree d b) N then 0 else c b.

Lemma split_coeffs (c : P) N : c == trunc c (low_indices N) + high_part c N.
Proof.
  intros b. change (c b == trunc c (low_indices N) b + high_part c N b).
  rewrite trunc_at by apply of_degrees_nodup. unfold high_part.
  destruct (in_dec (mi_eq_dec d) b (low_indices N)) as [I|I]; destruct (Nat.ltb (mi_degree d b) N) eqn:L.
  - ring.
  - exfalso. apply in_degrees_below in I. unfold degree in I. simpl in I. apply Nat.ltb_ge in L. lia.
  - exfalso. apply I, in_degrees_below, Nat.ltb_lt, L.
  - ring.
Qed.

Lemma hurwitz_weight_half rr (a : multi_index d) :
  (hurwitz_weight (rr / 2) a == qpow (Qmake 1 2) (degree a) * hurwitz_weight rr a)%Q.
Proof.
  unfold hurwitz_weight. rewrite !Qpower_qpow. unfold Qdiv. rewrite qpow_mul.
  change (/ 2)%Q with (Qmake 1 2). ring.
Qed.

Lemma high_part_l1 (c : P) rr Mc N : (0 <= rr)%Q -> l1_bounded c rr Mc ->
  l1_bounded (high_part c N) (rr / 2) (Mc * qpow (Qmake 1 2) N).
Proof.
  intros R0 Hc L HL. set (u := inject_Q (qpow (Qmake 1 2) N) : R).
  assert (U0 : 0 <= u) by (apply inject_Q_nonneg, qpow_nonneg; discriminate).
  rewrite archimedean.Qmult, mulC, weighted_sum_terms.
  apply (le_trans _ (lsum (fun b => u * weight_term rr c b) L)).
  - apply lsum_le. intros b _. pose proof (weight_term_nonneg rr c b R0) as W0.
    unfold weight_term at 1, high_part. destruct (Nat.ltb (mi_degree d b) N) eqn:Lt.
    + rewrite alg_zero, norm_vzero, (mulC 0), mul0. apply mul_pos_pos; assumption.
    + apply Nat.ltb_ge in Lt. rewrite (iq_eq _ _ (hurwitz_weight_half rr b)), archimedean.Qmult.
      setoid_replace (`|c b| * (inject_Q (qpow (Qmake 1 2) (degree b)) * inject_Q (hurwitz_weight rr b)))
        with (weight_term rr c b * inject_Q (qpow (Qmake 1 2) (degree b))) by (unfold weight_term; ring).
      rewrite (mulC u). apply mul_le_compat_pos; [exact W0|]. unfold u.
      rewrite <- !(iq_eq _ _ (qhalf_qpow _)), <- !npow_inv2_qhalf. apply npow_inv2_anti, Lt.
  - rewrite <- lsum_mul_l. apply mul_le_compat_pos; [exact U0|apply Hc, HL].
Qed.
End MonomialValues.

Section CompositionBound.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingC: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERingC : (ComSemiRingTheory (A := E)).
Context {d : nat}.
Local Abbreviation P := H[multi_index d, E].
Local Abbreviation T := H[nat, E].
Add Ring PRingC : (ComSemiRingTheory (A := P)).
Add Ring TRingC : (ComSemiRingTheory (A := T)).

Variable y : nat -> T.
Variables (s m : Q).
Hypothesis Hs : (0 <= s)%Q.
Hypothesis Hm : (0 <= m)%Q.
Hypothesis Hy : forall j, (j < d)%nat -> l1_bounded (y j) s m.

Lemma idx_coord_idx0 i : idx_coord (J := multi_index d) i idx0 = 0%nat.
Proof. unfold idx_coord, idx0. cbn [to_mi of_mi multi_index_IndexSet idx_dim]. apply mi_coord0. Qed.

Lemma hcomp_mono0 e : hcomp (d := d) y (mono idx0 e) == mono (J := nat) 0%nat e.
Proof.
  intros [|n].
  - rewrite (proj1 (hcomp_chain_rule (d := d) y)). unfold mono.
    destruct (idx_eq_dec _ _) as [_|C]; [|contradiction C; reflexivity].
    destruct (idx_eq_dec _ _) as [_|C]; [reflexivity|contradiction C; reflexivity].
  - rewrite (proj2 (hcomp_chain_rule (d := d) y)). transitivity (0 : E).
    + apply sum_zero; intros i Hi.
      rewrite (hurwitz_mul_upto _ 0 _ (pdiff 0 (y i)) n); [apply hurwitz_mul_zero_l| |reflexivity].
      intros k _. rewrite (hcomp_proper y _ _ (pdiff_mono_zero (J := multi_index d) i idx0 e (idx_coord_idx0 i)) k).
      apply hcomp_zero.
    + unfold mono. destruct (idx_eq_dec _ _) as [C|_]; [discriminate C|reflexivity].
Qed.

Lemma hurwitz_weight_add_unit r (b : multi_index d) i : (i < d)%nat ->
  (hurwitz_weight r (J := multi_index d) (mi_add d b (mi_unit d i))
   == r * hurwitz_weight r (J := multi_index d) b * / inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b))))%Q.
Proof.
  intros Hi. unfold hurwitz_weight, degree, idx_fact, idx_coord. cbn [to_mi multi_index_IndexSet idx_dim].
  rewrite mi_degree_add_unit, mi_fact_add_unit by exact Hi. rewrite !Qpower_qpow. cbn [qpow].
  rewrite Nat2Z.inj_mul, inject_Z_mult.
  assert (F0 : ~ (inject_Z (Z.of_nat (mi_fact d b)) == 0)%Q)
    by (intro C; unfold Qeq in C; simpl in C; pose proof (mi_fact_pos d b); lia).
  assert (S0 : ~ (inject_Z (Z.of_nat (S (mi_coord d i b))) == 0)%Q) by (intro C; unfold Qeq in C; simpl in C; lia).
  field. split; assumption.
Qed.

(* x_i o y is y_i with the constant coefficient set to 0 *)
Lemma comp_var_bound i L : (i < d)%nat -> weighted_sum (hcomp (d := d) y (hurwitz_var i)) s L <= weighted_sum (y i) s L.
Proof.
  intros Hi. rewrite !weighted_sum_terms. apply lsum_le. intros n _. unfold weight_term.
  rewrite (mulC (norm _)), (mulC (norm (y i n))).
  apply mul_le_compat_pos; [apply inject_Q_nonneg, hurwitz_weight_nonneg, Hs|].
  destruct n as [|n]; [|rewrite (hcomp_var_S y i n Hi); apply le_refl].
  assert (Z : hcomp (d := d) y (hurwitz_var i) 0%nat == vzero).
  { rewrite (proj1 (hcomp_chain_rule (d := d) y)), <- alg_zero. exact (hurwitz_var_const (J := multi_index d) (K := E) i Hi). }
  rewrite Z, norm_vzero. apply norm_nonneg.
Qed.

Lemma comp_mono_bound a : forall c L, NoDup L ->
  weighted_sum (hcomp (d := d) y (mono a c)) s L <= `|c| * inject_Q (hurwitz_weight m a).
Proof.
  remember (mi_degree d a) as n eqn:Hn. revert a Hn.
  induction n as [|n IH]; intros a Hn c L HL.
  - assert (a = mi0 d) as -> by (apply mi_degree0_eq; symmetry; exact Hn).
    rewrite (weighted_sum_ext _ _ s L (hcomp_mono0 c)).
    apply (le_trans _ _ _ (weighted_sum_mono (J := nat) 0%nat c s L Hs HL)).
    change (mi0 d) with (idx0 (J := multi_index d)).
    rewrite (iq_eq _ _ (hurwitz_weight_idx0 (J := multi_index d) m)).
    change 0%nat with (idx0 (J := nat)). rewrite (iq_eq _ _ (hurwitz_weight_idx0 (J := nat) s)). apply le_refl.
  - destruct (mi_pred d a ltac:(lia)) as [i [b [Hi ->]]].
    rewrite mi_degree_add_unit in Hn by exact Hi.
    set (inv := inject_Q (/ inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b)))) : R).
    assert (Ec : hcomp (d := d) y (mono (mi_add d b (mi_unit d i)) c) == hcomp (d := d) y (hurwitz_var i) * hcomp (d := d) y (mono b (vscale inv c))).
    { rewrite (hcomp_proper y _ _ (mono_split b i c Hi)). apply (hom_mul (f := hcomp (d := d) y)). }
    rewrite (weighted_sum_ext _ _ s L Ec).
    change (weighted_sum (hurwitz_mul (hcomp (d := d) y (hurwitz_var i)) (hcomp (d := d) y (mono b (vscale inv c)))) s L
            <= `|c| * inject_Q (hurwitz_weight m (mi_add d b (mi_unit d i)))).
    apply (le_trans _ _ _ (hurwitz_mul_weighted_sum _ _ s L Hs HL)).
    pose proof (le_trans _ _ _ (comp_var_bound i (left_support L) Hi) (Hy i Hi (left_support L) (NoDup_nodup _ _))) as B1.
    pose proof (IH b ltac:(lia) (vscale inv c) (right_support L) (NoDup_nodup _ _)) as B2.
    apply (le_trans _ (inject_Q m * (`|vscale inv c| * inject_Q (hurwitz_weight m b)))).
    { apply mul_le_le_compat_pos; [apply weighted_sum_nonneg, Hs|apply weighted_sum_nonneg, Hs|exact B1|exact B2]. }
    assert (I0 : 0 <= inv) by (apply inject_Q_nonneg, Qinv_le_0_compat; unfold QArith_base.Qle; simpl; lia).
    rewrite norm_scale, (abs_pos inv I0).
    rewrite (iq_eq _ _ (hurwitz_weight_add_unit m b i Hi)), !archimedean.Qmult. unfold inv.
    setoid_replace (inject_Q m * (inject_Q (/ inject_Z (Z.of_nat (S (idx_coord i b)))) * `|c| * inject_Q (hurwitz_weight m b)))
      with (`|c| * (inject_Q m * inject_Q (hurwitz_weight m b) * inject_Q (/ inject_Z (Z.of_nat (S (idx_coord i b))))))
      by ring.
    apply le_refl.
Qed.

Theorem comp_l1_bounded g rho K : (m <= rho)%Q -> l1_bounded g rho K -> l1_bounded (hcomp (d := d) y g) s K.
Proof.
  intros Hmr Hg L HL.
  set (N := S (list_max L)).
  assert (HN : forall n, In n L -> (n < N)%nat).
  { intros n Hn. unfold N. pose proof (proj1 (list_max_le L (list_max L)) (le_n _)) as F.
    rewrite Forall_forall in F. specialize (F n Hn). lia. }
  assert (Eq : forall n, In n L -> hcomp (d := d) y g n == hcomp (d := d) y (trunc g (low_indices N)) n).
  { intros n Hn. rewrite (hcomp_proper y _ _ (split_coeffs g N) n).
    transitivity (hcomp (d := d) y (trunc g (low_indices N)) n + hcomp (d := d) y (high_part g N) n); [exact (hcomp_add y _ _ n)|].
    assert (Z : hcomp (d := d) y (high_part g N) n == 0).
    { unfold hcomp. apply msum_zero; intros a. unfold high_part.
      destruct (Nat.ltb (mi_degree d a) N) eqn:Lt; [ring|].
      apply Nat.ltb_ge in Lt. rewrite mdpow_low; [ring|]. specialize (HN n Hn). lia. }
    rewrite Z. ring. }
  rewrite (weighted_sum_ext_in _ _ s L Eq).
  assert (Tr : forall l n, hcomp (d := d) y (trunc g l) n == asum (fun a => hcomp (d := d) y (mono a (g a)) n) l).
  { induction l as [|a l IH]; intros n.
    - exact (hcomp_zero y n).
    - transitivity (hcomp (d := d) y (mono a (g a)) n + hcomp (d := d) y (trunc g l) n); [exact (hcomp_add y _ _ n)|].
      simpl asum. rewrite IH. reflexivity. }
  rewrite (weighted_sum_ext _ _ s L (Tr (low_indices N))).
  apply (le_trans _ _ _ (weighted_sum_asum_le (fun a n => hcomp (d := d) y (mono a (g a)) n) (low_indices N) s L Hs)).
  apply (le_trans _ (lsum (fun a => `|g a| * inject_Q (hurwitz_weight rho a)) (low_indices N))).
  { apply lsum_le; intros a _. apply (le_trans _ _ _ (comp_mono_bound a (g a) L HL)).
    apply mul_le_compat_pos; [apply norm_nonneg|].
    apply archimedean.Qle, hurwitz_weight_le; [exact Hm|exact Hmr]. }
  pose proof (Hg (low_indices N) (of_degrees_nodup 0 N)) as B.
  rewrite weighted_sum_terms in B. exact B.
Qed.
End CompositionBound.

(** * Evaluation of a composition *)
Section CompositionEval.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingE: (ComRingTheory (A := R)).
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.
Add Ring ERingE : (ComSemiRingTheory (A := E)).
Context {d : nat}.
Local Abbreviation P := H[multi_index d, E].
Local Abbreviation T := H[nat, E].
Local Abbreviation G := (germ (J := nat) (E := E)).

Variable y : nat -> T.
Variables (s m : Q).
Hypothesis Hs : (0 < s)%Q.
Hypothesis Hm : (0 <= m)%Q.
Hypothesis Hy0 : forall j, (j < d)%nat -> y j 0%nat == 0.
Hypothesis Hy : forall j, (j < d)%nat -> l1_bounded (y j) s m.

Variables (t : Time) (v : E^d).
Hypothesis Ht : `|t| <= inject_Q (s / 2).
Hypothesis Hv : forall j, (j < d)%nat -> exists (h : G) (Hh : in_half_radius (K := Time) h (time_point t)),
  (forall n, germ_coeffs h n == y j n) /\ germ_eval h (time_point t) Hh == tuple_nth j v 0%V.

Local Abbreviation comp := (hcomp (d := d) y).

Lemma germ_const (e : E) : exists (h : G) (Hh : in_half_radius (K := Time) h (time_point t)),
  (forall n, germ_coeffs h n == mono (J := nat) 0%nat e n) /\ germ_eval h (time_point t) Hh == e.
Proof.
  assert (B : l1_bounded (mono (J := nat) 0%nat e) s (qupper (`|e|))).
  { intros L HL. apply (le_trans _ _ _ (weighted_sum_mono 0%nat e s L (Qlt_le_weak _ _ Hs) HL)).
    change 0%nat with (idx0 (J := nat)). rewrite (iq_eq _ _ (hurwitz_weight_idx0 s)), Q1, mul1. apply qupper_spec. }
  set (h := {| germ_coeffs := mono (J := nat) 0%nat e; germ_radius := s; germ_bound := qupper (`|e|); germ_radius_pos := Hs; germ_l1 := B |}).
  exists h, (in_half_radius_time h t Ht). split; [reflexivity|]. symmetry.
  apply (germ_eval_unique _ _ _ _ (qupper (`|e|))). intros [|N].
  - unfold germ_partial, vsub. simpl. rewrite vopp_vzero, vadd0, mulC, mul1. apply qupper_spec.
  - rewrite germ_partial_tterm, vsum_S_fun, (vsum_ext _ (fun _ => 0%V)), vsum_vzero, vadd0.
    + unfold tterm. cbn [act_pow]. change (germ_coeffs h 0%nat) with e. change (![0]) with (1 : R). rewrite vscale1, vsub_diag, norm_vzero.
      apply mul_pos_pos; [apply npow_pos, inv2_pos|apply inject_Q_nonneg, (germ_bound_nonneg h)].
    + intros n _. unfold tterm. change (germ_coeffs h (S n)) with (0 : E).
      rewrite alg_zero, act_pow_vzero. apply vscale_vzero.
Qed.

(* the monomial of index a is a product of the variables, hence (e x^[a] o y)(t) = e v^a / a! *)
Lemma comp_eval_mono a : forall e, exists (h : G) (Hh : in_half_radius (K := Time) h (time_point t)),
  (forall n, germ_coeffs h n == comp (mono a e) n) /\ germ_eval h (time_point t) Hh == germ_term (J := multi_index d) (K := E) (fun _ => e) v a.
Proof.
  remember (mi_degree d a) as n eqn:Hn. revert a Hn. induction n as [|n IH]; intros a Hn e.
  - assert (a = mi0 d) as -> by (apply mi_degree0_eq; symmetry; exact Hn).
    destruct (germ_const e) as [h [Hh [Ec Ev]]]. exists h, Hh. split.
    + intros k. rewrite Ec. symmetry. exact (hcomp_mono0 y e k).
    + rewrite Ev. unfold germ_term. change (mi0 d) with (idx0 (J := multi_index d)) at 1.
      rewrite inv_idx_fact0, vscale1. symmetry. apply act_mono_zero.
  - destruct (mi_pred d a ltac:(lia)) as [i [b [Hi ->]]]. rewrite mi_degree_add_unit in Hn by exact Hi.
    set (inv := inject_Q (/ inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b)))) : R).
    destruct (Hv i Hi) as [h1 [H1 [Ec1 Ev1]]], (IH b ltac:(lia) (inv *: e)%V) as [h2 [H2 [Ec2 Ev2]]].
    exists (germ_mul h1 h2), (coords_le_min _ _ _ H1 H2). split.
    + assert (E1 : (germ_coeffs h1 : T) == comp (hurwitz_var i))
        by (intros l; rewrite Ec1; symmetry; apply hcomp_var; [exact Hi|apply Hy0, Hi]).
      assert (E2 : (germ_coeffs h2 : T) == comp (mono b (inv *: e)%V)) by (intros l; apply Ec2).
      assert (Em : (germ_coeffs h1 * germ_coeffs h2 : T) == comp (mono (mi_add d b (mi_unit d i)) e)); [|intros k; exact (Em k)].
      rewrite E1, E2, <- (hom_mul (f := comp)).
      symmetry. apply hcomp_proper, mono_split, Hi.
    + rewrite (germ_eval_mul _ _ _ H1 H2), Ev1, Ev2. unfold germ_term. cbn [to_mi multi_index_IndexSet idx_dim].
      rewrite act_mono_add_unit, inv_idx_fact_add_unit by exact Hi. fold inv.
      rewrite (act_mono_scale d _ b inv e), !mul_vscale_r, <- !vscale_mul. reflexivity.
Qed.

Lemma comp_eval_trunc c L : exists (h : G) (Hh : in_half_radius (K := Time) h (time_point t)),
  (forall n, germ_coeffs h n == comp (trunc c L) n) /\ germ_eval h (time_point t) Hh == vsum_list (germ_term (J := multi_index d) (K := E) c v) L.
Proof.
  induction L as [|a L [h2 [H2 [Ec2 Ev2]]]].
  - destruct (germ_const 0) as [h [Hh [Ec Ev]]]. exists h, Hh. split; [|rewrite Ev; apply alg_zero].
    intros n. rewrite Ec. transitivity (0 : E); [|symmetry; exact (hom_zero (f := comp) n)].
    unfold mono. destruct (idx_eq_dec _ _); reflexivity.
  - destruct (comp_eval_mono a (c a)) as [h1 [H1 [Ec1 Ev1]]].
    exists (germ_add h1 h2), (coords_le_min _ _ _ H1 H2). split.
    + intros n. simpl. rewrite Ec1, Ec2, <- alg_add. symmetry. exact (hcomp_add y _ _ n).
    + rewrite (germ_eval_add _ _ _ H1 H2), Ev1, Ev2. reflexivity.
Qed.

Theorem comp_eval (g : germ (J := multi_index d) (E := E)) Hx (h : G) Hh : (m <= germ_radius g / 2)%Q ->
  (forall n, germ_coeffs h n == comp (germ_coeffs g) n) -> germ_eval h (time_point t) Hh == germ_eval g v Hx.
Proof.
  intros Hg Ec. apply (germ_eval_unique _ _ _ _ (germ_bound g)). intros N.
  destruct (comp_eval_trunc (germ_coeffs g) (low_indices N)) as [h1 [H1 [Ec1 Ev1]]].
  pose proof (comp_l1_bounded y s m (Qlt_le_weak _ _ Hs) Hm Hy _ _ _ Hg
                (high_part_l1 _ _ _ N (germ_radius_nonneg g) (germ_bounded g))) as B.
  set (h2 := {| germ_coeffs := comp (high_part (germ_coeffs g) N); germ_radius := s; germ_radius_pos := Hs; germ_l1 := B |}).
  pose proof (in_half_radius_time h2 t Ht : in_half_radius (K := Time) h2 (time_point t)) as H2.
  assert (Ep : germ_partial g v N == germ_eval h1 (time_point t) H1)
    by (rewrite Ev1; unfold low_indices; rewrite vsum_list_flat_map; reflexivity).
  rewrite Ep, (germ_eval_ext h (germ_add h1 h2) _ (time_point t) Hh (coords_le_min _ _ _ H1 H2)), (germ_eval_add _ _ _ H1 H2), vsub_vadd_l.
  - apply (le_trans _ _ _ (germ_eval_bound h2 _ H2)). simpl germ_bound.
    rewrite npow_inv2_qhalf, (iq_eq _ _ (qhalf_qpow N)), archimedean.Qmult, mulC. apply le_refl.
  - intros n. rewrite Ec, (hcomp_proper y _ _ (split_coeffs (germ_coeffs g) N) n). simpl. rewrite <- alg_add, Ec1.
    exact (hcomp_add y _ _ n).
  - reflexivity.
Qed.
End CompositionEval.

Section CompositionOps.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.
Context {d : nat}.

(* germs y_0, ..., y_(d-1) with radius s and bound m *)
Variables (g : germ (J := multi_index d) (E := E)) (y : nat -> germ (J := nat) (E := E)) (s m : Q).
Hypothesis Hs : (0 < s)%Q.
Hypothesis Hm : (0 <= m)%Q.
Hypothesis Hyr : forall j, (j < d)%nat -> (s <= germ_radius (y j))%Q.
Hypothesis Hyb : forall j, (j < d)%nat -> (germ_bound (y j) <= m)%Q.
Hypothesis Hmr : (m <= germ_radius g)%Q.
Local Abbreviation yc := (fun j => germ_coeffs (y j)).

Lemma germs_l1 j : (j < d)%nat -> l1_bounded (yc j) s m.
Proof.
  intros Hj. apply (l1_bounded_bound_le _ _ _ _ (Hyb j Hj)).
  apply (l1_bounded_radius_le _ _ _ _ (Qlt_le_weak _ _ Hs) (Hyr j Hj) (germ_bounded (y j))).
Qed.

Definition germ_comp : germ (J := nat) (E := E) := {|
  germ_coeffs := hcomp (d := d) (fun j => germ_coeffs (y j)) (germ_coeffs g);
  germ_radius := s;
  germ_bound := germ_bound g;
  germ_radius_pos := Hs;
  germ_l1 := comp_l1_bounded yc s m (Qlt_le_weak _ _ Hs) Hm germs_l1 _ _ _ Hmr (germ_bounded g) |}.

Theorem germ_eval_comp (t : Time) Ht (v : E ^ d) Hv : (m <= germ_radius g / 2)%Q ->
  (forall j, (j < d)%nat -> germ_coeffs (y j) 0%nat == 0) ->
  (forall j Hyt, (j < d)%nat -> tuple_nth j v 0%V == germ_eval (y j) (time_point t) Hyt) ->
  germ_eval germ_comp (time_point t) Ht == germ_eval g v Hv.
Proof.
  intros Hmr2 Hy0 Ev.
  apply (comp_eval yc s m Hs Hm Hy0 germs_l1 t v); [| |exact Hmr2|reflexivity].
  - specialize (Ht 0%nat ltac:(cbn; lia)). exact Ht.
  - intros j Hj. assert (Hyt : in_half_radius (y j) (time_point t)).
    { intros i Hi. apply (le_trans _ _ _ (Ht i Hi)), archimedean.Qle, Qmult_le_compat_r; [apply Hyr, Hj|discriminate]. }
    exists (y j), Hyt. split; [reflexivity|symmetry; apply Ev, Hj].
Qed.
End CompositionOps.

(** * Evaluation of the derivative *)
Section EvalDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingD: (ComRingTheory (A := R)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.
Local Abbreviation G := (germ (J := nat) (E := E)).

Lemma half_radius_nonneg (g : G) : (0 <= germ_radius g / 2)%Q.
Proof. pose proof (germ_radius_pos g). apply Qle_shift_div_l; lra. Qed.

Lemma eval_series (g : G) (t : K) Hx :
  vconverges_to (vps_sum (fun n => (![n] *: germ_coeffs g n)%V) t) (germ_eval g (time_point t) Hx).
Proof.
  intros eps He. destruct (germ_partial_converges g _ Hx eps He) as [N0 HN]. exists N0. intros N HNN.
  unfold vps_sum. rewrite (vsum_ext _ (tterm (germ_coeffs g) t)) by (intros n _; apply act_pow_vscale).
  rewrite <- germ_partial_tterm. apply HN, HNN.
Qed.

Theorem germ_eval_derivative_on (f f' : G) (F F' : K -> E) :
  (forall n, germ_coeffs f' n == germ_coeffs f (S n)) -> (germ_radius f' <= germ_radius f)%Q ->
  (forall t Hx, `|t| <= inject_Q (germ_radius f' / 2) -> F t == germ_eval f (time_point t) Hx) ->
  (forall t Hx, `|t| <= inject_Q (germ_radius f' / 2) -> F' t == germ_eval f' (time_point t) Hx) ->
  is_derivative_on (fun t => `|t| <= inject_Q (germ_radius f' / 2)) F F'.
Proof.
  intros Hd Hr HF HF'. set (r := germ_radius f) in *. set (s := germ_radius f') in *.
  pose proof (germ_radius_pos f) as Rp. fold r in Rp.
  assert (Rt' : ~ (r == 0)%Q) by (intro; lra).
  assert (Hsr : forall x : K, `|x| <= inject_Q (s / 2) -> `|x| <= inject_Q (r / 2)).
  { intros x Hx. apply (le_trans _ _ _ Hx). apply archimedean.Qle. unfold Qdiv. apply Qmult_le_compat_r; [exact Hr|discriminate]. }
  apply (ps_derivative (fun n => vscale ![n] (germ_coeffs f n)) (inject_Q (germ_bound f)) (inject_Q (/ r)) (inject_Q (s / 2))).
  - apply inject_Q_nonneg, germ_bound_nonneg.
  - apply inject_Q_nonneg, Qinv_le_0_compat. lra.
  - apply inject_Q_nonneg, half_radius_nonneg.
  - rewrite <- Q1, <- archimedean.Qplus, <- !archimedean.Qmult. apply archimedean.Qle.
    apply (Qle_trans _ (s / r)); [apply Qle_lteq; right; simpl; field; exact Rt'|].
    apply Qle_shift_div_r; [exact Rp|]. rewrite Qmult_1_l. exact Hr.
  - intros n. rewrite norm_scale, (abs_pos ![n]) by apply invfact_pos.
    pose proof (l1_bounded_coeff (germ_coeffs f) r (germ_bound f) n (germ_bounded f)) as C.
    unfold hurwitz_weight in C. rewrite nat_degree, nat_fact, Qpower_qpow in C.
    assert (W : inject_Q (qpow r n / inject_Z (Z.of_nat (fact n)))%Q == (inject_Q (qpow r n) * ![n] : R)).
    { rewrite invfact_Q, <- archimedean.Qmult. apply injectQ_proper.
      rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0. rewrite positive_nat_Z. reflexivity. }
    rewrite W in C. rewrite npow_inject_qpow.
    assert (I1 : inject_Q (qpow (/ r) n) * inject_Q (qpow r n) == (1 : R)).
    { rewrite <- archimedean.Qmult, <- qpow_mul, <- Q1. apply injectQ_proper.
      rewrite (qpow_eq _ 1) by (field; exact Rt'). clear. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. }
    setoid_replace (![n] * `|germ_coeffs f n|)
      with (inject_Q (qpow (/ r) n) * (`|germ_coeffs f n| * (inject_Q (qpow r n) * ![n])))
      by (setoid_replace (inject_Q (qpow (/ r) n) * (`|germ_coeffs f n| * (inject_Q (qpow r n) * ![n])))
            with ((inject_Q (qpow (/ r) n) * inject_Q (qpow r n)) * (![n] * `|germ_coeffs f n|)) by ring;
          rewrite I1; ring).
    rewrite (mulC (inject_Q (germ_bound f))).
    apply mul_le_compat_pos; [apply inject_Q_nonneg, qpow_nonneg, Qinv_le_0_compat; lra|exact C].
  - intros x Ix. exact Ix.
  - intros x Ix. pose proof (in_half_radius_time f x (Hsr x Ix)) as Hx.
    intros eps He. destruct (eval_series f x Hx eps He) as [N0 HN]. exists N0. intros N HNN.
    rewrite (HF x Hx Ix). apply HN, HNN.
  - intros x Ix. pose proof (in_half_radius_time f' x Ix) as Hx.
    intros eps He. destruct (eval_series f' x Hx eps He) as [N0 HN]. exists N0. intros N HNN.
    rewrite (HF' x Hx Ix). unfold vps_sum in *.
    rewrite (vsum_ext _ (fun n => act_pow x n (vscale ![n] (germ_coeffs f' n)))); [apply HN, HNN|].
    intros n _. unfold vps_deriv. apply act_pow_proper.
    rewrite (Hd n), <- !vscale_mul. apply vscale_proper; [|reflexivity].
    pose proof (ntimes_invfact n 1) as NI. rewrite ntimes_spec, !mul1 in NI.
    rewrite ntimes_spec, mul1. rewrite <- NI. ring.
Defined.
End EvalDerivative.

Section RealEvalDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Local Abbreviation G := (germ (J := nat) (E := E)).

Definition time_eval (g : G) (t : R) : E :=
  germ_eval g (time_point (K := R) (sym_proj (inject_Q (germ_radius g / 2)) t))
    (in_half_radius_time (K := R) g _ (sym_proj_abs _ (inject_Q_nonneg _ (half_radius_nonneg g)) t)).

Lemma time_eval_id (g : G) t (Ht : abs t <= inject_Q (germ_radius g / 2)) Hx :
  time_eval g t == germ_eval g (time_point (K := R) t) Hx.
Proof. unfold time_eval. apply germ_eval_time_proper, sym_proj_id, abs_interval, Ht. Qed.

Theorem germ_eval_derivative (f f' : G) :
  (forall n, germ_coeffs f' n == germ_coeffs f (S n)) -> (germ_radius f' <= germ_radius f)%Q ->
  is_derivative (time_eval f) (time_eval f')
    (- inject_Q (germ_radius f' / 2)) (inject_Q (germ_radius f' / 2)).
Proof.
  intros Hd Hr.
  assert (Hsr : forall t, abs t <= inject_Q (germ_radius f' / 2) -> abs t <= inject_Q (germ_radius f / 2)).
  { intros t Ht. apply (le_trans _ _ _ Ht). apply archimedean.Qle. unfold Qdiv. apply Qmult_le_compat_r; [exact Hr|discriminate]. }
  refine (is_derivative_on_mono _ _ _ _ _ (germ_eval_derivative_on (K := R) f f' (time_eval f) (time_eval f') Hd Hr _ _)).
  - intros t It. apply abs_between; apply It.
  - intros t Hx Ht. apply (time_eval_id f t (Hsr t Ht)).
  - intros t Hx Ht. apply (time_eval_id f' t Ht).
Defined.
End RealEvalDerivative.
