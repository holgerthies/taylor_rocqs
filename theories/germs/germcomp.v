(* Composition of germs; evaluation of germs commutes with +, * and composition. *)
From Stdlib Require Import Qminmax ZArith QArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers multiindex hurwitz formalsolution hurwitzcomp.
Require Import polyivp normedspace derivative powerseries germ.
Import ListNotations.

(* Composition of germs.  For a germ g in d variables and univariate series y_1, ..., y_d
   over a normed algebra E with y_j(0) = 0 and ||y_j||_s <= m, the composition g o y
   (hurwitzcomp.v) satisfies ||g o y||_s <= ||g||_rho whenever m <= rho, and, if E is
   complete and m <= rho / 2, evaluating g o y at t with |t| <= s / 2 gives g evaluated at
   the point (y_1(t), ..., y_d(t)). *)
(* multi-index facts: coordinates of sums, and removing a unit *)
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

(* a Hurwitz series is determined by its constant coefficient and its partial derivatives *)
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

(* the monomial with coefficient c at a *)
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

(* x_i times a monomial *)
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
  - (* degree 0: b = idx0 *)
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
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

(* |t^n c_n / n!| <= K th^n  for |t| <= th s and ||c||_s <= K *)
Lemma tterm_bound (c : H[nat, E]) s K th (t : Time) n : (0 <= s)%Q -> (0 <= th)%Q ->
  l1_bounded c s K -> `|t| <= inject_Q (th * s) ->
  `|tterm c t n| <= inject_Q K * inject_Q (qpow th n).
Proof.
  intros S0 T0 Hb Ht. apply (le_trans _ _ _ (tterm_norm c t n)).
  pose proof (l1_bounded_coeff c s K n Hb) as C.
  unfold hurwitz_weight in C. rewrite nat_degree, nat_fact, Qpower_qpow in C.
  assert (W : inject_Q (qpow s n / inject_Z (Z.of_nat (fact n)))%Q == (inject_Q (qpow s n) * ![n] : R)).
  { rewrite invfact_Q, <- archimedean.Qmult. apply injectQ_proper.
    rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0. rewrite positive_nat_Z. reflexivity. }
  rewrite W in C.
  apply (le_trans _ (inject_Q (qpow th n) * (inject_Q (qpow s n) * ![n]) * `|c n|)).
  - setoid_replace (inject_Q (qpow th n) * (inject_Q (qpow s n) * ![n]) * `|c n|)
      with (`|c n| * ![n] * (inject_Q (qpow th n) * inject_Q (qpow s n))) by ring.
    setoid_replace (npow (`|t|) n * ![n] * `|c n|) with (`|c n| * ![n] * npow (`|t|) n) by ring.
    apply mul_le_compat_pos; [apply mul_pos_pos; [apply norm_nonneg|apply invfact_pos]|].
    rewrite <- archimedean.Qmult, <- qpow_mul, <- npow_inject_qpow.
    apply npow_monotone; [apply norm_nonneg|]. exact Ht.
  - setoid_replace (inject_Q (qpow th n) * (inject_Q (qpow s n) * ![n]) * `|c n|)
      with (inject_Q (qpow th n) * (`|c n| * (inject_Q (qpow s n) * ![n]))) by ring.
    rewrite (mulC (inject_Q K)). apply mul_le_compat_pos; [apply inject_Q_nonneg, qpow_nonneg, T0|exact C].
Qed.

Lemma vsum_tterm_bound (c : H[nat, E]) s K th (t : Time) N : (0 <= s)%Q -> (0 <= th)%Q -> (th < 1)%Q ->
  l1_bounded c s K -> `|t| <= inject_Q (th * s) ->
  `|vsum (tterm c t) N| <= inject_Q K * inject_Q (cq th).
Proof.
  intros S0 T0 T1 Hb Ht. apply (le_trans _ _ _ (norm_vsum _ _)).
  assert (K0 : 0 <= (inject_Q K : R)).
  { apply inject_Q_nonneg. apply Qle_of. rewrite Q0. apply (Hb nil), NoDup_nil. }
  apply (le_trans _ (sum (fun j => inject_Q K * inject_Q (qpow th (0 + j))) N)).
  - apply sum_le. intros n _. apply (tterm_bound c s K th t n S0 T0 Hb Ht).
  - apply (le_trans _ _ _ (geo_sum_le _ th 0 N K0 T0 T1)). simpl qpow.
    apply mul_le_compat_pos; [exact K0|]. apply archimedean.Qle. lra.
Qed.

(* a univariate series bounded at s as a germ *)
Definition time_germ (c : H[nat, E]) s K (Hs : (0 < s)%Q) (Hb : l1_bounded c s K) : germ (J := nat) (E := E) :=
  {| germ_coeffs := c; germ_radius := s; germ_bound := K; germ_radius_pos := Hs; germ_l1 := Hb |}.

(* in one variable the partial sums of the evaluation are the partial sums of the series *)
Lemma germ_partial_tterm (g : germ (J := nat) (E := E)) (t : Time) N :
  germ_partial g (time_point t) N == vsum (tterm (germ_coeffs g) t) N.
Proof.
  unfold germ_partial, vsum; induction (seq 0 N) as [|n l IH]; [reflexivity|].
  cbn [vsum_list]; rewrite IH; apply vadd_proper; [|reflexivity].
  unfold germ_block, germ_term, tterm; rewrite nat_of_degree; cbn [vsum_list].
  rewrite vadd0. cbn [to_mi nat_IndexSet idx_dim act_mono fst snd].
  unfold time_point; rewrite tuple_nth_cons_hd.
  apply vscale_proper; [rewrite inv_idx_fact_nat, invfact_Q; reflexivity|reflexivity].
Qed.

(* its series at t, |t| <= th s with th <= 1/2, converges geometrically to its value *)
Lemma time_germ_geo (c : H[nat, E]) s K Hs Hb th (t : Time) Ht : (0 <= th)%Q -> (th <= Qmake 1 2)%Q ->
  `|t| <= inject_Q (th * s) ->
  geo_series (tterm c t) (inject_Q K) th (germ_eval (time_germ c s K Hs Hb) (time_point t) Ht).
Proof.
  intros T0 T1 Hts. set (g := time_germ c s K Hs Hb).
  pose proof (germ_bound_nonneg g) as K0. simpl in K0.
  apply geo_of_limit; [exact T0|lra|apply inject_Q_nonneg, K0| |].
  - intros n. apply (tterm_bound c s K th t n); [lra|exact T0|exact Hb|exact Hts].
  - intros eps He. destruct (geo_small K (Qmake 1 2) eps K0 ltac:(discriminate) ltac:(reflexivity) He) as [N HN].
    exists N. intros M HM.
    assert (Ep : vsum (tterm c t) M == germ_partial g (time_point t) M) by (symmetry; apply germ_partial_tterm).
    rewrite Ep. apply (le_trans _ _ _ (germ_eval_spec g _ Ht M)). simpl germ_bound.
    rewrite npow_inv2_qhalf, <- archimedean.Qmult. apply archimedean.Qle.
    apply (Qle_trans _ (K * (qpow (Qmake 1 2) M * cq (Qmake 1 2)))); [|apply HN, HM].
    rewrite qhalf_qpow. pose proof (cq_ge1 (Qmake 1 2) ltac:(discriminate) ltac:(reflexivity)) as C1.
    pose proof (qpow_nonneg (Qmake 1 2) M ltac:(discriminate)) as P0.
    set (a := qpow (Qmake 1 2) M) in *. set (b := cq (Qmake 1 2)) in *. clearbody a b.
    assert (AK : (0 <= a * K)%Q) by (apply Qmult_le_0_compat; assumption). nra.
Qed.
End TimeValue.

Section WeightedMonomials.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingW: (ComRingTheory (A := R)).
Context {J : Type} `{IndexSet J}.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

(* sums of zeros, and the weighted norm of a monomial *)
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

(* the indices k with S k in L *)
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

(* a series vanishing at 0 is bounded by s times its derivative *)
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

(* the value of a series vanishing at 0 with geometric terms of ratio 1/2 *)
Lemma geo_value_norm (c : H[nat, E]) K (t : Time) v : c 0%nat == 0 ->
  geo_series (tterm c t) K (Qmake 1 2) v -> `|v| <= K.
Proof.
  intros C0 [_ [_ [_ [_ T]]]]. specialize (T 1%nat).
  assert (S1 : vsum (tterm c t) 1 == vzero).
  { unfold vsum. simpl vsum_list. rewrite vadd0. unfold tterm. cbn [act_pow]. rewrite C0, alg_zero. apply vscale_vzero. }
  rewrite S1 in T. unfold vsub in T. rewrite vopp_vzero, vadd0 in T.
  apply (le_trans _ _ _ T).
  assert (X : (qpow (Qmake 1 2) 1 * cq (Qmake 1 2) == 1)%Q) by (compute; reflexivity).
  rewrite (iq_eq _ _ X), Q1, mul1. apply le_refl.
Qed.
End TimeBounds.

(* monomial values and truncations of series in d variables *)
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

(* monomials x^a y in the algebra E acting on itself *)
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
  == hurwitz_var i * mono b (vscale (inject_Q (/ inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b))))) e).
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

(* truncations: the sum of the monomials c_a x^a / a! over a in L *)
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

(* the part of degree >= N *)
Definition high_part (c : P) (N : nat) : P := fun b => if Nat.ltb (mi_degree d b) N then 0 else c b.

Lemma in_low_indices N b : In b (low_indices N) <-> (mi_degree d b < N)%nat.
Proof.
  unfold low_indices. rewrite in_flat_map. split.
  - intros [n [Hn Hb]]. apply in_seq in Hn. apply of_degree_spec in Hb. unfold degree in Hb. simpl in Hb. lia.
  - intros Hb. exists (mi_degree d b). split; [apply in_seq; lia|]. apply of_degree_spec. reflexivity.
Qed.

Lemma split_coeffs (c : P) N : c == trunc c (low_indices N) + high_part c N.
Proof.
  intros b. change (c b == trunc c (low_indices N) b + high_part c N b).
  rewrite trunc_at by apply of_degrees_nodup. unfold high_part.
  destruct (in_dec (mi_eq_dec d) b (low_indices N)) as [I|I]; destruct (Nat.ltb (mi_degree d b) N) eqn:L.
  - ring.
  - exfalso. apply in_low_indices in I. apply Nat.ltb_ge in L. lia.
  - exfalso. apply I, in_low_indices, Nat.ltb_lt, L.
  - ring.
Qed.

Lemma hurwitz_weight_half rr (a : multi_index d) :
  (hurwitz_weight (rr / 2) a == qpow (Qmake 1 2) (degree a) * hurwitz_weight rr a)%Q.
Proof.
  unfold hurwitz_weight. rewrite !Qpower_qpow. unfold Qdiv. rewrite qpow_mul.
  change (/ 2)%Q with (Qmake 1 2). ring.
Qed.

(* ||c_{>=N}||_(r/2) <= 2^-N ||c||_r *)
Lemma high_part_l1 (c : P) rr Mc N : (0 <= rr)%Q -> l1_bounded c rr Mc ->
  l1_bounded (high_part c N) (rr / 2) (Mc * qpow (Qmake 1 2) N).
Proof.
  intros R0 Hc.
  assert (Hw : forall L, weighted_sum (high_part c N) (rr / 2) L <= inject_Q (qpow (Qmake 1 2) N) * weighted_sum c rr L).
  { induction L as [|b L IH]; simpl.
    - setoid_replace (inject_Q (qpow (Qmake 1 2) N) * 0) with (0 : R) by ring. apply le_refl.
    - setoid_replace (inject_Q (qpow (Qmake 1 2) N) * (`|c b| * inject_Q (hurwitz_weight rr b) + weighted_sum c rr L))
        with (inject_Q (qpow (Qmake 1 2) N) * (`|c b| * inject_Q (hurwitz_weight rr b))
              + inject_Q (qpow (Qmake 1 2) N) * weighted_sum c rr L) by ring.
      apply le_le_plus_le; [|exact IH].
      assert (QN : 0 <= inject_Q (qpow (Qmake 1 2) N)) by (apply inject_Q_nonneg, qpow_nonneg; discriminate).
      assert (W0 : 0 <= inject_Q (hurwitz_weight rr b)) by (apply inject_Q_nonneg, hurwitz_weight_nonneg, R0).
      unfold high_part. destruct (Nat.ltb (mi_degree d b) N) eqn:Lt.
      + rewrite alg_zero, norm_vzero. setoid_replace (0 * inject_Q (hurwitz_weight (rr / 2) b)) with (0 : R) by ring.
        apply mul_pos_pos; [exact QN|apply mul_pos_pos; [apply norm_nonneg|exact W0]].
      + apply Nat.ltb_ge in Lt. rewrite (iq_eq _ _ (hurwitz_weight_half rr b)), archimedean.Qmult.
        setoid_replace (inject_Q (qpow (Qmake 1 2) N) * (`|c b| * inject_Q (hurwitz_weight rr b)))
          with (`|c b| * inject_Q (hurwitz_weight rr b) * inject_Q (qpow (Qmake 1 2) N)) by ring.
        setoid_replace (`|c b| * (inject_Q (qpow (Qmake 1 2) (degree b)) * inject_Q (hurwitz_weight rr b)))
          with (`|c b| * inject_Q (hurwitz_weight rr b) * inject_Q (qpow (Qmake 1 2) (degree b))) by ring.
        apply mul_le_compat_pos; [apply mul_pos_pos; [apply norm_nonneg|exact W0]|].
        apply archimedean.Qle. change (qpow (Qmake 1 2) (mi_degree d b) <= qpow (Qmake 1 2) N)%Q.
        replace (mi_degree d b) with (N + (mi_degree d b - N))%nat by lia.
        pose proof (qpow_add (Qmake 1 2) N (mi_degree d b - N)) as QA.
        pose proof (qpow_nonneg (Qmake 1 2) N ltac:(discriminate)).
        pose proof (qpow_le1 (Qmake 1 2) (mi_degree d b - N) ltac:(discriminate) ltac:(discriminate)).
        set (v := qpow (Qmake 1 2) (N + (mi_degree d b - N))) in *.
        set (u := qpow (Qmake 1 2) N) in *. set (w := qpow (Qmake 1 2) (mi_degree d b - N)) in *. clearbody u v w. nra. }
  intros L HL. apply (le_trans _ _ _ (Hw L)). rewrite archimedean.Qmult, (mulC (inject_Q Mc)).
  apply mul_le_compat_pos; [apply inject_Q_nonneg, qpow_nonneg; discriminate|apply Hc, HL].
Qed.
End MonomialValues.

(* the weighted norm of a composition *)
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
Hypothesis Hy0 : forall j, (j < d)%nat -> y j 0%nat == 0.
Hypothesis Hy : forall j, (j < d)%nat -> l1_bounded (y j) s m.

Lemma idx_coord_idx0 i : idx_coord (J := multi_index d) i idx0 = 0%nat.
Proof. unfold idx_coord, idx0. cbn [to_mi of_mi multi_index_IndexSet idx_dim]. apply mi_coord0. Qed.

(* a constant composes to itself *)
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

(* the composition of a monomial: ||c x^a / a! o y||_s <= |c| m^|a| / a! *)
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
    assert (Ec : hcomp (d := d) y (mono (mi_add d b (mi_unit d i)) c) == y i * hcomp (d := d) y (mono b (vscale inv c))).
    { rewrite (hcomp_proper y _ _ (mono_split b i c Hi)), (hom_mul (f := hcomp (d := d) y)).
      rewrite (hcomp_var y i Hi (Hy0 i Hi)). reflexivity. }
    rewrite (weighted_sum_ext _ _ s L Ec).
    change (weighted_sum (hurwitz_mul (y i) (hcomp (d := d) y (mono b (vscale inv c)))) s L
            <= `|c| * inject_Q (hurwitz_weight m (mi_add d b (mi_unit d i)))).
    apply (le_trans _ _ _ (hurwitz_mul_weighted_sum _ _ s L Hs HL)).
    pose proof (Hy i Hi (left_support L) (NoDup_nodup _ _)) as B1.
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

(* ||g o y||_s <= ||g||_rho for m <= rho *)
Theorem comp_l1_bounded g rho K : (m <= rho)%Q -> l1_bounded g rho K -> l1_bounded (hcomp (d := d) y g) s K.
Proof.
  intros Hmr Hg L HL.
  set (N := S (list_max L)).
  assert (HN : forall n, In n L -> (n < N)%nat).
  { intros n Hn. unfold N. pose proof (proj1 (list_max_le L (list_max L)) (le_n _)) as F.
    rewrite Forall_forall in F. specialize (F n Hn). lia. }
  (* only the coefficients of degree < N matter *)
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

(* evaluating a composition: (g o y)(t) = g(y_1(t), ..., y_d(t)) *)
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
Add Ring PRingE : (ComSemiRingTheory (A := P)).

Variable y : nat -> T.
Variables (s m : Q).
Hypothesis Hs : (0 <= s)%Q.
Hypothesis Hm : (0 <= m)%Q.
Hypothesis Hy0 : forall j, (j < d)%nat -> y j 0%nat == 0.
Hypothesis Hy : forall j, (j < d)%nat -> l1_bounded (y j) s m.

(* the time t and the values v_j = y_j(t), given by the series of y_j at t *)
Variable t : Time.
Hypothesis Ht : `|t| <= inject_Q (Qmake 1 2 * s).
Variable v : E^d.
Hypothesis Hv : forall j, (j < d)%nat -> geo_series (tterm (y j) t) (inject_Q m) (Qmake 1 2) (tuple_nth j v vzero).

Local Abbreviation comp := (hcomp (d := d) y).

(* the value e v^a / a! of a monomial at v *)
Definition mval (a : multi_index d) (e : E) : E :=
  vscale (inv_idx_fact a) (act_mono d (fun i => tuple_nth i v vzero) a e).

Lemma comp_conv_var i : (i < d)%nat -> taylor_conv comp t (hurwitz_var i) (tuple_nth i v vzero).
Proof.
  intros Hi. exists (inject_Q m), (Qmake 1 2). refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (Hv i Hi)).
  intros n. apply tterm_proper. symmetry. apply hcomp_var; [exact Hi|apply Hy0, Hi].
Qed.

Lemma comp_conv_mono a : forall e, taylor_conv comp t (mono a e) (mval a e).
Proof.
  remember (mi_degree d a) as n eqn:Hn. revert a Hn.
  induction n as [|n IH]; intros a Hn e.
  - assert (a = mi0 d) as -> by (apply mi_degree0_eq; symmetry; exact Hn).
    apply (taylor_conv_proper comp t (mono idx0 e) _ e); [reflexivity| |].
    + unfold mval. rewrite inv_idx_fact0, vscale1. symmetry. apply act_mono_zero.
    + apply taylor_conv_const. intros k. rewrite (hcomp_mono0 y e k).
      destruct k as [|k]; unfold mono; destruct (idx_eq_dec _ _) as [C|C];
        [reflexivity|exfalso; apply C; reflexivity|discriminate C|reflexivity].
  - destruct (mi_pred d a ltac:(lia)) as [i [b [Hi ->]]].
    rewrite mi_degree_add_unit in Hn by exact Hi.
    set (inv := inject_Q (/ inject_Z (Z.of_nat (S (idx_coord (J := multi_index d) i b)))) : R).
    apply (taylor_conv_proper comp t (hurwitz_var i * mono b (vscale inv e)) _
             (mul (tuple_nth i v vzero) (mval b (vscale inv e)))).
    + symmetry. apply (mono_split b i e Hi).
    + unfold mval. rewrite act_mono_add_unit by exact Hi. cbv beta.
      rewrite inv_idx_fact_add_unit by exact Hi. fold inv.
      rewrite (act_mono_scale d _ b inv e), !mul_vscale_r, <- !vscale_mul. reflexivity.
    + refine (taylor_conv_mul comp t _ _ _ _ (comp_conv_var i Hi) _). apply IH; lia.
Qed.

Lemma comp_conv_trunc c L : taylor_conv comp t (trunc c L) (vsum_list (fun a => mval a (c a)) L).
Proof.
  induction L as [|a L IH].
  - apply (taylor_conv_proper comp t 0 _ 0); [reflexivity|apply alg_zero|].
    apply taylor_conv_const. intros n. transitivity ((0 : T) n); [exact (hom_zero (f := comp) n)|].
    destruct n; reflexivity.
  - apply (taylor_conv_proper comp t (mono a (c a) + trunc c L) _
             (vadd (mval a (c a)) (vsum_list (fun a => mval a (c a)) L))); [reflexivity|reflexivity|].
    exact (taylor_conv_add comp t _ _ _ _ (comp_conv_mono a (c a)) IH).
Qed.

(* the series of g o y at t converges to g(v) *)
Theorem comp_eval (g : germ (J := multi_index d) (E := E)) (Hx : in_half_radius g v) :
  (m <= germ_radius g / 2)%Q -> vconverges_to (vsum (tterm (comp (germ_coeffs g)) t)) (germ_eval g v Hx).
Proof.
  intros Hg. set (c := germ_coeffs g). set (Mg := germ_bound g). set (rho := germ_radius g) in *.
  pose proof (germ_l1 g) as Hc. fold c Mg rho in Hc.
  pose proof (germ_radius_pos g) as Rp. fold rho in Rp.
  pose proof (germ_bound_nonneg g) as Mg0. fold Mg in Mg0.
  set (h := Qmake 1 2) in *.
  assert (H0 : (0 <= h)%Q) by discriminate. assert (H1 : (h < 1)%Q) by reflexivity.
  intros eps He.
  set (Kq := (Mg * (1 + cq h))%Q).
  assert (Ch : (1 <= cq h)%Q) by (apply cq_ge1; [discriminate|reflexivity]).
  assert (Kq0 : (0 <= Kq)%Q) by (unfold Kq; apply Qmult_le_0_compat; lra).
  destruct (geo_small Kq h (eps / 2) Kq0 H0 H1 ltac:(apply Qlt_shift_div_l; [reflexivity|lra])) as [N HN].
  specialize (HN N (le_n N)).
  (* the truncation converges to the partial sum of degree < N *)
  destruct (comp_conv_trunc c (low_indices N)) as [Kp [qp Gp]].
  destruct (geo_converges _ _ _ _ Gp (eps / 2) ltac:(apply Qlt_shift_div_l; [reflexivity|lra])) as [K0 HK].
  exists K0. intros K HK0. specialize (HK K HK0).
  set (Pt := vsum_list (fun a => mval a (c a)) (low_indices N)) in *.
  assert (EP : Pt == germ_partial g v N).
  { unfold Pt, germ_partial, germ_block, low_indices. rewrite vsum_list_flat_map. reflexivity. }
  (* split into truncation and high part *)
  assert (Split : vsum (tterm (comp c) t) K
                  == vadd (vsum (tterm (comp (trunc c (low_indices N))) t) K) (vsum (tterm (comp (high_part c N)) t) K)).
  { rewrite <- vsum_vadd. apply vsum_ext. intros n _. rewrite <- tterm_add. apply tterm_proper.
    rewrite <- hom_add. apply hom_proper, split_coeffs. }
  rewrite Split.
  (* the high part is small *)
  assert (Hr : l1_bounded (high_part c N) (rho / 2) (Mg * qpow h N)) by (apply high_part_l1; [lra|exact Hc]).
  assert (Ht' : l1_bounded (comp (high_part c N)) s (Mg * qpow h N)).
  { apply (comp_l1_bounded y s m Hs Hm Hy0 Hy (high_part c N) (rho / 2)); [exact Hg|exact Hr]. }
  pose proof (vsum_tterm_bound _ s _ h t K Hs H0 H1 Ht' Ht) as Bt.
  (* the evaluation error *)
  pose proof (germ_eval_spec g v Hx N) as Ev. rewrite <- EP in Ev. fold Mg in Ev.
  set (w := germ_eval g v Hx) in *.
  set (A := vsum (tterm (comp (trunc c (low_indices N))) t) K) in *.
  set (B := vsum (tterm (comp (high_part c N)) t) K) in *.
  apply (le_trans _ _ _ (norm_vsub_triangle _ Pt _)).
  assert (D : vsub Pt (vadd A B) == vadd (vsub Pt A) (vsub vzero B)).
  { rewrite <- vsub_vadd, vadd0. reflexivity. }
  rewrite D.
  assert (NB : `|vsub vzero B| == `|B|) by (unfold vsub; rewrite vadd0_l; apply norm_vopp).
  apply (le_trans _ (npow inv2 N * inject_Q Mg + (inject_Q (eps / 2) + `|B|))).
  { apply le_le_plus_le; [exact Ev|]. apply (le_trans _ _ _ (norm_triangle _ _)). rewrite NB.
    apply le_le_plus_le; [exact HK|apply le_refl]. }
  apply (le_trans _ (npow inv2 N * inject_Q Mg + (inject_Q (eps / 2) + inject_Q (Mg * qpow h N) * inject_Q (cq h)))).
  { apply le_le_plus_le; [apply le_refl|]. apply le_le_plus_le; [apply le_refl|exact Bt]. }
  rewrite npow_inv2_qhalf, <- !archimedean.Qmult, <- !archimedean.Qplus. apply archimedean.Qle.
  rewrite qhalf_qpow. fold h.
  pose proof (qpow_nonneg h N H0) as P0.
  unfold Kq in HN. set (u := qpow h N) in *. set (z := cq h) in *. clearbody u z.
  assert (X : (u * Mg + Mg * u * z == Mg * (1 + z) * u)%Q) by ring.
  assert (Y : (Mg * (1 + z) * u <= Mg * (1 + z) * (u * z))%Q).
  { assert (0 <= Mg * (1 + z) * u)%Q by (apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; lra). nra. }
  assert (E2 : (eps / 2 + eps / 2 == eps)%Q) by field.
  set (e2 := (eps / 2)%Q) in *. clearbody e2. lra.
Qed.
End CompositionEval.

(* Evaluation of germs commutes with addition, multiplication and composition.
   Germs over a complete normed algebra E are evaluated at points x : K^d, where E is a
   normed module over the normed algebra K with k (x y) = (k x) y (AlgebraModule).  The block of degree n of g at x is
   the n-th term at time 1 of the composition of g with the linear series a_i s, where
   a_i = x_i 1 (germ_block_hcomp).  Since composition is a semiring homomorphism, the
   series of sums and products of germs are sums and Cauchy products of series, which
   gives (f + g)(x) = f(x) + g(x) and (f g)(x) = f(x) g(x).  For univariate inner germs
   y_j with y_j(0) = 0, the composition evaluates as (g o y)(t) = g(y_1(t), ..., y_d(t)). *)

Local Open Scope algebra_scope.

(* composition with linear inner series a_i s *)
Section LinearComposition.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingL: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERingL : (ComSemiRingTheory (A := E)).
Context {d : nat}.
Local Abbreviation P := H[multi_index d, E].
Local Abbreviation T := H[nat, E].
Add Ring PRingL : (ComSemiRingTheory (A := P)).
Add Ring TRingL : (ComSemiRingTheory (A := T)).

(* the series c s *)
Definition lin (c : E) : T := fun n => match n with 1%nat => c | _ => 0 end.

Lemma binomial_1 n : binomial n 1 = n.
Proof. induction n as [|n IH]; [reflexivity|]. simpl. rewrite IH. destruct n; reflexivity. Qed.

Lemma lin_mul_0 c (S : T) : (lin c * S) 0%nat == 0.
Proof.
  rewrite hurwitz_mul_nat. apply sum_zero. intros k Hk.
  replace k with 0%nat by lia. transitivity (ntimes (binomial 0 0) (0 : E)); [apply ntimes_proper; simpl; ring|apply ntimes_zero].
Qed.

Lemma lin_mul_S c (S : T) n : (lin c * S) (Datatypes.S n) == ntimes (Datatypes.S n) (c * S n).
Proof.
  rewrite hurwitz_mul_nat.
  rewrite (sum_single _ 1 _); [| lia |].
  2: { intros k Hk Nk. destruct k as [|[|k]]; [|lia|];
       [transitivity (ntimes (binomial (Datatypes.S n) 0) (0 : E))|transitivity (ntimes (binomial (Datatypes.S n) (Datatypes.S (Datatypes.S k))) (0 : E))];
       (apply ntimes_proper; simpl; ring) || apply ntimes_zero. }
  rewrite binomial_1. simpl lin. replace (Datatypes.S n - 1)%nat with n by lia. reflexivity.
Qed.

Variable a : nat -> E.
Local Abbreviation y := (fun i => lin (a i)).

(* the value e a^b / b! of a monomial at a, a acting by multiplication *)
Definition lin_mval (b : multi_index d) (e : E) : E := vscale (inv_idx_fact b) (act_mono d a b e).

Lemma invfact_ntimes_S n : ![Datatypes.S n] * ntimes (Datatypes.S n) (1 : R) == ![n].
Proof.
  pose proof (ntimes_invfact n (1 : R)) as NI. rewrite !mul1 in NI. rewrite <- NI.
  rewrite !ntimes_spec. ring.
Qed.

(* the n-th coefficient of e x^b / b! o y, divided by n!, is e a^b / b! if n = |b| *)
Lemma hcomp_lin_mono b : forall e n,
  vscale ![n] (hcomp y (mono b e) n) == if Nat.eqb n (mi_degree d b) then lin_mval b e else vzero.
Proof.
  remember (mi_degree d b) as m eqn:Hm. revert b Hm.
  induction m as [|m IH]; intros b Hm e n.
  - assert (b = mi0 d) as -> by (apply mi_degree0_eq; symmetry; exact Hm).
    rewrite (hcomp_mono0 y e n). unfold mono. destruct n as [|n].
    + destruct (idx_eq_dec _ _) as [_|C]; [|contradiction C; reflexivity]. simpl Nat.eqb.
      unfold lin_mval. change (mi0 d) with (idx0 (J := multi_index d)). rewrite inv_idx_fact0, act_mono_zero.
      change (![0]) with (1 : R). rewrite !vscale1. reflexivity.
    + destruct (idx_eq_dec _ _) as [C|_]; [discriminate C|]. simpl Nat.eqb. rewrite alg_zero. apply vscale_vzero.
  - destruct (mi_pred d b ltac:(lia)) as [i [c [Hi ->]]].
    rewrite mi_degree_add_unit in Hm by exact Hi. assert (Hc : mi_degree d c = m) by lia.
    set (inv := inject_Q (/ inject_Z (Z.of_nat (Datatypes.S (idx_coord (J := multi_index d) i c)))) : R).
    assert (Ec : hcomp y (mono (mi_add d c (mi_unit d i)) e) == y i * hcomp y (mono c (vscale inv e))).
    { rewrite (hcomp_proper y _ _ (mono_split c i e Hi)), (hom_mul (f := hcomp y)).
      rewrite (hcomp_var y i Hi (reflexivity _)). reflexivity. }
    rewrite (Ec n). destruct n as [|n].
    + rewrite lin_mul_0, alg_zero, vscale_vzero. reflexivity.
    + rewrite lin_mul_S, ntimes_vscale, <- vscale_mul, invfact_ntimes_S, <- mul_vscale_r.
      rewrite (IH c (eq_sym Hc) (vscale inv e) n). cbn [Nat.eqb].
      destruct (Nat.eqb n m); [|apply mul_vzero_r].
      unfold lin_mval. rewrite act_mono_add_unit by exact Hi.
      rewrite inv_idx_fact_add_unit by exact Hi. fold inv.
      rewrite (act_mono_scale d _ c inv e), !mul_vscale_r, <- !vscale_mul. apply vscale_proper; [ring|reflexivity].
Qed.

Lemma vsum_list_ext_in {X} (f g : X -> E) l : (forall x, In x l -> f x == g x) -> vsum_list f l == vsum_list g l.
Proof.
  induction l as [|x l IH]; intros Hfg; [reflexivity|]. simpl.
  rewrite (Hfg x (or_introl eq_refl)), IH by (intros z Hz; apply Hfg; right; exact Hz). reflexivity.
Qed.

Lemma vsum_list_zero_in {X} (f : X -> E) l : (forall x, In x l -> f x == vzero) -> vsum_list f l == vzero.
Proof.
  induction l as [|x l IH]; intros Hf; [reflexivity|]. simpl.
  rewrite (Hf x (or_introl eq_refl)), IH by (intros z Hz; apply Hf; right; exact Hz). apply vadd0.
Qed.

Lemma asum_app {X} (h : X -> E) l1 l2 : asum h (l1 ++ l2) == asum h l1 + asum h l2.
Proof. induction l1 as [|x l IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma vscale_asum {X} (c : R) (h : X -> E) l : vscale c (asum h l) == vsum_list (fun x => vscale c (h x)) l.
Proof.
  induction l as [|x l IH]; simpl; [rewrite alg_zero; apply vscale_vzero|].
  rewrite alg_add, vscale_addr, IH. reflexivity.
Qed.

(* the n-th coefficient of g o y, divided by n!, is the block of degree n of g at a *)
Lemma hcomp_lin_coeff (g : P) n :
  vscale ![n] (hcomp y g n) == vsum_list (fun b => lin_mval b (g b)) (of_degree (J := multi_index d) n).
Proof.
  assert (S1 : hcomp y g n == hcomp y (trunc g (low_indices (S n))) n + hcomp y (high_part g (S n)) n).
  { rewrite (hcomp_proper y _ _ (split_coeffs g (S n)) n). exact (hcomp_add y _ _ n). }
  assert (Z : hcomp y (high_part g (S n)) n == 0).
  { unfold hcomp. apply msum_zero; intros b. unfold high_part.
    destruct (Nat.ltb (mi_degree d b) (S n)) eqn:Lt; [ring|].
    apply Nat.ltb_ge in Lt. rewrite mdpow_low by lia. ring. }
  assert (Tr : forall l, hcomp y (trunc g l) n == asum (fun b => hcomp y (mono b (g b)) n) l).
  { induction l as [|b l IH]; [exact (hcomp_zero y n)|].
    transitivity (hcomp y (mono b (g b)) n + hcomp y (trunc g l) n); [exact (hcomp_add y _ _ n)|].
    simpl asum. rewrite IH. reflexivity. }
  assert (L : low_indices (S n) = low_indices n ++ of_degree (J := multi_index d) n).
  { unfold low_indices. rewrite seq_S, flat_map_app. simpl. rewrite app_nil_r. reflexivity. }
  rewrite S1, Z, Tr, L, asum_app, add0, alg_add, vscale_addr, !vscale_asum.
  rewrite (vsum_list_zero_in _ (low_indices n)), vadd0_l.
  - apply vsum_list_ext_in. intros b Hb. apply of_degree_spec in Hb.
    rewrite hcomp_lin_mono. cbn [degree multi_index_IndexSet to_mi] in Hb.
    replace (Nat.eqb n (mi_degree d b)) with true by (symmetry; apply Nat.eqb_eq; rewrite <- Hb; reflexivity). reflexivity.
  - intros b Hb. apply in_low_indices in Hb. rewrite hcomp_lin_mono.
    replace (Nat.eqb n (mi_degree d b)) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.
End LinearComposition.

Section EvalOps.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingO: (ComRingTheory (A := R)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.
Add Ring ERingO : (ComSemiRingTheory (A := E)).

(* limits are unique *)
Lemma vconverges_unique (u : nat -> E) v w : vconverges_to u v -> vconverges_to u w -> v == w.
Proof.
  intros Hv Hw. apply vsub_eq. apply le_closed. intros eps He.
  assert (He2 : (0 < eps / 2)%Q) by (apply Qlt_shift_div_l; [reflexivity|rewrite Qmult_0_l; exact He]).
  destruct (Hv _ He2) as [N1 H1]. destruct (Hw _ He2) as [N2 H2].
  specialize (H1 (N1 + N2)%nat ltac:(lia)). specialize (H2 (N1 + N2)%nat ltac:(lia)).
  apply (le_trans _ _ _ (norm_vsub_triangle v (u (N1 + N2)%nat) w)).
  apply (le_trans _ (inject_Q (eps / 2) + inject_Q (eps / 2))).
  { apply le_le_plus_le; [exact H1|rewrite norm_vsub_sym; exact H2]. }
  rewrite <- archimedean.Qplus. setoid_replace (0 + inject_Q eps) with (inject_Q eps : R) by ring.
  apply archimedean.Qle. apply Qle_lteq. right. field.
Qed.

Lemma taylor_conv_unique {P : Type} `{SemiRing (A := P)} (tau : P -> H[nat, E]) `{!SemiRingHom tau}
  {Time : Type} `{NormedAlgebra (CR := CR) Time} `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}
  (t : Time) g v w : taylor_conv tau t g v -> taylor_conv tau t g w -> v == w.
Proof.
  intros Cv Cw. apply (vconverges_unique (vsum (tterm (tau g) t))); apply taylor_conv_converges; assumption.
Qed.

(* M 2^-N becomes small *)
Lemma inv2_small (M eps : Q) : (0 <= M)%Q -> (0 < eps)%Q ->
  exists N0, forall N, (N0 <= N)%nat -> npow inv2 N * inject_Q M <= (inject_Q eps : R).
Proof.
  intros M0 He. destruct (geo_small M (Qmake 1 2) eps M0 ltac:(discriminate) ltac:(reflexivity) He) as [N0 HN].
  exists N0. intros N HN'.
  rewrite npow_inv2_qhalf, <- archimedean.Qmult. apply archimedean.Qle.
  apply (Qle_trans _ (M * (qpow (Qmake 1 2) N * cq (Qmake 1 2)))); [|apply HN, HN'].
  rewrite qhalf_qpow. pose proof (cq_ge1 (Qmake 1 2) ltac:(discriminate) ltac:(reflexivity)) as C1.
  pose proof (qpow_nonneg (Qmake 1 2) N ltac:(discriminate)) as P0.
  set (a := qpow (Qmake 1 2) N) in *. set (b := cq (Qmake 1 2)) in *. clearbody a b.
  assert (AK : (0 <= a * M)%Q) by (apply Qmult_le_0_compat; assumption). nra.
Qed.

(* the partial sums of a germ converge to its value *)
Lemma germ_partial_converges {J : Type} `{IndexSet J} (g : germ (J := J) (E := E)) (x : K ^ idx_dim) Hx :
  vconverges_to (germ_partial g x) (germ_eval g x Hx).
Proof.
  intros eps He. destruct (inv2_small (germ_bound g) eps (germ_bound_nonneg g) He) as [N0 HN].
  exists N0. intros N HN'. apply (le_trans _ _ _ (germ_eval_spec g x Hx N)). apply HN, HN'.
Qed.

(* the value of a univariate germ depends only on the time, not on the proof of the bound *)
Lemma germ_eval_time_proper (g : germ (J := nat) (E := E)) (t1 t2 : K) H1 H2 :
  t1 == t2 -> germ_eval g (time_point t1) H1 == germ_eval g (time_point t2) H2.
Proof.
  intros Et. apply (vconverges_unique (vsum (tterm (germ_coeffs g) t1))).
  - intros eps He. destruct (germ_partial_converges g _ H1 eps He) as [N0 HN]. exists N0. intros N HN'.
    rewrite <- germ_partial_tterm. apply HN, HN'.
  - intros eps He. destruct (germ_partial_converges g _ H2 eps He) as [N0 HN]. exists N0. intros N HN'.
    rewrite (vsum_ext _ (tterm (germ_coeffs g) t2)) by (intros n _; apply tterm_proper_t, Et).
    rewrite <- germ_partial_tterm. apply HN, HN'.
Qed.

(* the action of x is multiplication by the coordinates a_i = x_i 1 *)
Lemma act_pow_alg (k : K) n x : act_pow k n x == act_pow (NormedModule0 := algebra_module) (act k 1) n x.
Proof.
  induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH, (act_mul_one k). reflexivity.
Qed.

Lemma act_mono_alg dd (f : nat -> K) (b : multi_index dd) x :
  act_mono dd f b x == act_mono (NormedModule0 := algebra_module) dd (fun i => act (f i) 1) b x.
Proof.
  revert f; induction dd as [|dd IH]; intros f; simpl; [reflexivity|].
  rewrite act_pow_alg. apply act_pow_proper. apply IH.
Qed.

Context {d : nat}.
Local Abbreviation G := (germ (J := multi_index d) (E := E)).

Definition coord_values (x : K ^ d) (i : nat) : E := act (tuple_nth i x vzero) 1.
Local Abbreviation lin_comp x := (hcomp (fun i => lin (coord_values x i))).

(* the block of degree n of g at x is the n-th term at time 1 of g o (a s) *)
Lemma germ_block_hcomp (g : G) x n : germ_block g x n == vscale ![n] (lin_comp x (germ_coeffs g) n).
Proof.
  rewrite (hcomp_lin_coeff (coord_values x)). unfold germ_block. apply vsum_list_ext_in. intros b _.
  unfold germ_term, lin_mval. cbn [to_mi multi_index_IndexSet idx_dim]. rewrite act_mono_alg. reflexivity.
Qed.

(* the value of g at x is the value at time 1 of g o (a s) *)
Theorem germ_eval_conv (g : G) x Hx : taylor_conv (lin_comp x) (1 : R) (germ_coeffs g) (germ_eval g x Hx).
Proof.
  pose proof (germ_bound_nonneg g) as M0.
  assert (Tm : forall n, tterm (lin_comp x (germ_coeffs g)) (1 : R) n == germ_block g x n).
  { intros n. rewrite tterm_real, germ_block_hcomp, (npow_one (A := R)). apply vscale_proper; [ring|reflexivity]. }
  exists (inject_Q (germ_bound g)), (Qmake 1 2).
  apply geo_of_limit; [discriminate|reflexivity|rewrite <- Q0; apply archimedean.Qle, M0| |].
  - intros n. rewrite Tm. unfold germ_block.
    eapply le_trans; [apply (fun Hr Hx' => germ_terms_bound (germ_coeffs g) (germ_radius g) _ _ n Hr Hx'); [apply germ_radius_nonneg|exact Hx|]|].
    + intros b Hb. apply of_degree_spec in Hb. lia.
    + rewrite npow_inv2_qhalf, (iq_eq _ _ (qhalf_qpow n)), (mulC (inject_Q (germ_bound g))).
      apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle, qpow_nonneg; discriminate|].
      apply germ_l1, of_degree_nodup.
  - intros eps He. destruct (germ_partial_converges g x Hx eps He) as [N0 HN]. exists N0. intros N HN'.
    unfold vsum. rewrite (vsum_list_ext_in _ (germ_block g x)) by (intros; apply Tm). apply HN, HN'.
Qed.

(* evaluation commutes with addition *)
Theorem germ_eval_add (f g : G) (x : K ^ d) Hf Hg Hfg :
  germ_eval (germ_add f g) x Hfg == vadd (germ_eval f x Hf) (germ_eval g x Hg).
Proof.
  apply (taylor_conv_unique (lin_comp x) (1 : R) (germ_coeffs f + germ_coeffs g)).
  - apply (taylor_conv_proper (lin_comp x) (1 : R) (germ_coeffs (germ_add f g)) _ (germ_eval (germ_add f g) x Hfg)); [|reflexivity|apply germ_eval_conv].
    intros b. change (vadd (germ_coeffs f b) (germ_coeffs g b) == germ_coeffs f b + germ_coeffs g b).
    symmetry. apply alg_add.
  - apply taylor_conv_add; (apply germ_eval_conv || apply hcomp_hom).
Qed.

(* evaluation commutes with multiplication *)
Theorem germ_eval_mul (f g : G) (x : K ^ d) Hf Hg Hfg :
  germ_eval (germ_mul f g) x Hfg == mul (germ_eval f x Hf) (germ_eval g x Hg).
Proof.
  apply (taylor_conv_unique (lin_comp x) (1 : R) (germ_coeffs f * germ_coeffs g)).
  - apply (taylor_conv_proper (lin_comp x) (1 : R) (germ_coeffs (germ_mul f g)) _ (germ_eval (germ_mul f g) x Hfg)); [reflexivity|reflexivity|apply germ_eval_conv].
  - apply taylor_conv_mul; (apply germ_eval_conv || apply hcomp_hom).
Qed.
End EvalOps.

(* composition of germs: g o y for univariate germs y_j with y_j(0) = 0 *)
Section CompositionOps.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.
Context {d : nat}.

(* the inner series y_j are bounded by m on radius s, and m is at most half the radius of g *)
Variables (g : germ (J := multi_index d) (E := E)) (y : nat -> H[nat, E]) (s m : Q).
Hypothesis Hs : (0 < s)%Q.
Hypothesis Hm : (0 <= m)%Q.
Hypothesis Hy0 : forall j, (j < d)%nat -> y j 0%nat == 0.
Hypothesis Hy : forall j, (j < d)%nat -> l1_bounded (y j) s m.
Hypothesis Hmr : (m <= germ_radius g / 2)%Q.

Lemma half_le_radius : (m <= germ_radius g)%Q.
Proof.
  pose proof (germ_radius_nonneg g) as R0. apply (Qle_trans _ _ _ Hmr).
  apply Qle_shift_div_r; [reflexivity|]. destruct (germ_radius g) as [a b].
  unfold QArith_base.Qle in *. simpl in *. nia.
Qed.

Definition germ_comp : germ (J := nat) (E := E) :=
  time_germ (hcomp (d := d) y (germ_coeffs g)) s (germ_bound g) Hs
    (comp_l1_bounded y s m (Qlt_le_weak _ _ Hs) Hm Hy0 Hy (germ_coeffs g) (germ_radius g) (germ_bound g)
       half_le_radius (germ_l1 g)).

(* evaluation commutes with composition: (g o y)(t) = g(y_1(t), ..., y_d(t)) *)
Theorem germ_eval_comp (t : Time) Ht (v : E ^ d) Hv :
  (forall j (Hj : (j < d)%nat) Hyt, tuple_nth j v vzero == germ_eval (time_germ (y j) s m Hs (Hy j Hj)) (time_point t) Hyt) ->
  germ_eval germ_comp (time_point t) Ht == germ_eval g v Hv.
Proof.
  intros Ev.
  assert (Ht' : `|t| <= inject_Q (Qmake 1 2 * s)).
  { specialize (Ht 0%nat ltac:(cbn; lia)). unfold time_point in Ht. cbn [idx_dim nat_IndexSet] in Ht. rewrite tuple_nth_cons_hd in Ht.
    rewrite (iq_eq _ (germ_radius germ_comp / 2)); [exact Ht|]. cbn [germ_comp time_germ germ_radius]. field. }
  apply (vconverges_unique (vsum (tterm (hcomp (d := d) y (germ_coeffs g)) t))).
  - intros eps He. destruct (germ_partial_converges germ_comp (time_point t) Ht eps He) as [N0 HN].
    exists N0. intros N HN'. change (hcomp (d := d) y (germ_coeffs g)) with (germ_coeffs germ_comp).
    rewrite <- germ_partial_tterm. apply HN, HN'.
  - apply (comp_eval y s m (Qlt_le_weak _ _ Hs) Hm Hy0 Hy t Ht' v); [|exact Hmr].
    intros j Hj. refine (geo_ext _ _ _ _ _ _ (fun n => reflexivity _) (symmetry (Ev j Hj Ht)) _).
    apply time_germ_geo; [discriminate|apply Qle_refl|exact Ht'].
Qed.
End CompositionOps.

(* Evaluation commutes with the derivative.  If f' is a germ of D f whose radius s is at most
   the radius of f, then every function F with F(t) = f(t) for |t| <= s/2 has the derivative
   t |-> f'(t) on the ball |t| <= s/2 of the normed algebra K, for any extension of f'(t)
   (germ_eval_derivative_on).  Real times act by scalar multiplication; time_eval g is
   t |-> g(t) for |t| <= r / 2, r the radius of g (outside, t is projected onto the ball), and
   germ_eval_derivative is the case K = R on [-s/2, s/2]. *)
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

(* the partial sums of the series at t, as a power series in t *)
Lemma eval_series (g : G) (t : K) Hx :
  vconverges_to (vps_sum (fun n => vscale ![n] (germ_coeffs g n)) t) (germ_eval g (time_point t) Hx).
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
    pose proof (l1_bounded_coeff (germ_coeffs f) r (germ_bound f) n (germ_l1 f)) as C.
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

(* real times on an interval *)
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
