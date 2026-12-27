(*
   The Cauchy reals of the standard library, with limits that compute

   CRealConstructive of the standard library proves some facts that contain data, such as
   completeness, by opaque proofs, so that limits do not reduce in Rocq. Here they are
   proved again with transparent data. The reals and their operations are the same.

   Definitions:
     CauchyReals == the Cauchy reals as an instance of ConstructiveReals
*)
From Stdlib Require Import ZArith QArith Qpower Qabs Lqa Lia.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
From Stdlib Require Import QExtra ConstructiveCauchyReals ConstructiveCauchyRealsMult ConstructiveCauchyAbs ConstructiveRcomplete.
Local Open Scope Q_scope.

Definition creal_Q_lt (q r : Q) (H : q < r) : CRealLt (inject_Q q) (inject_Q r).
Proof.
  destruct (QarchimedeanLowExp2_Z ((r - q) * (1 # 2)) ltac:(lra)) as [n Hn].
  exists n. cbn. lra.
Defined.

Definition creal_plus_lt_compat_l (x y z : CReal) (H : CRealLt y z) : CRealLt (CReal_plus x y) (CReal_plus x z).
Proof.
  destruct H as [n Hn].
  destruct (QarchimedeanLowExp2_Z ((seq z n - seq y n - 2 * 2 ^ n) * (1 # 2)) ltac:(lra)) as [k Hk].
  exists (Z.min k n).
  assert (P : 2 ^ (Z.min k n) <= 2 ^ k) by (apply Qpower_le_compat_l; [lia|lra]).
  pose proof (cauchy y n (Z.min k n - 1)%Z n ltac:(lia) ltac:(lia)) as Y. pose proof (cauchy z n (Z.min k n - 1)%Z n ltac:(lia) ltac:(lia)) as Z.
  apply Qabs_Qlt_condition in Y, Z.
  unfold CReal_plus, CReal_plus_seq. rewrite !CReal_red_seq, !Qred_correct. lra.
Defined.

Lemma creal_midpoint (a b : CReal) p (H : 2 * 2 ^ p < seq b p - seq a p) :
  prod (CRealLt a (inject_Q (Qred ((seq a p + seq b p) * (1 # 2))))) (CRealLt (inject_Q (Qred ((seq a p + seq b p) * (1 # 2)))) b).
Proof.
  pose proof (Qred_correct ((seq a p + seq b p) * (1 # 2))) as Q. set (q := Qred _) in *. split.
  - apply (CReal_le_lt_trans _ _ _ (inject_Q_compare a p)), inject_Q_lt. lra.
  - apply (CReal_plus_lt_reg_l (- b)). rewrite CReal_plus_opp_l.
    apply (CReal_plus_lt_reg_r (- inject_Q q)).
    rewrite CReal_plus_assoc, CReal_plus_opp_r, CReal_plus_0_r, CReal_plus_0_l, <- opp_inject_Q.
    apply (CReal_le_lt_trans _ _ _ (inject_Q_compare (- b) p)), inject_Q_lt.
    destruct b as [bseq]; simpl in H, Q |- *. unfold CReal_opp_seq; rewrite CReal_red_seq. lra.
Qed.

Definition creal_Q_dense (a b : CReal) (H : CRealLt a b) : { q : Q & prod (CRealLt a (inject_Q q)) (CRealLt (inject_Q q) b) } :=
  existT _ _ (creal_midpoint a b (proj1_sig H) (proj2_sig H)).

Lemma pow2_neg p : 2 ^ Z.neg p == 1 # 2 ^ p.
Proof.
  assert (E : (1 ^ p = 1)%positive) by (apply Pos2Z.inj; rewrite Pos2Z.inj_pow; apply Z.pow_1_l; lia).
  change (/ 2 ^ Z.pos p == 1 # 2 ^ p). rewrite Qpower_decomp_pos, <- Pos2Z.inj_pow, E. reflexivity.
Qed.

Lemma from_cauchy_cv (x : nat -> CReal) (C : Un_cauchy_mod x) : seq_cv x (CReal_from_cauchy x C).
Proof.
  intros p. set (l := CReal_from_cauchy x C). set (P := (p + 1)%positive).
  pose proof (CReal_cv_self' l (Z.neg P)) as L. assert (E : seq l (Z.neg P) = CReal_from_cauchy_seq x C (Z.neg P)) by (unfold l, CReal_from_cauchy; rewrite CReal_red_seq; reflexivity).
  rewrite E in L. unfold CReal_from_cauchy_seq in L. cbn [CReal_from_cauchy_cm] in L.
  destruct (C (4 * 2 ^ P)%positive) as [n Hn]. exists n. intros i Hi.
  set (s := seq (x n) (Z.neg P - 2)%Z) in L. pose proof (CReal_cv_self' (x n) (Z.neg P - 2)%Z) as S. fold s in S.
  setoid_replace (x i - l)%CReal with ((x i - x n) + ((x n - inject_Q s) + (inject_Q s - l)))%CReal by ring.
  rewrite CReal_abs_minus_sym in L.
  apply (CReal_le_trans _ _ _ (CReal_abs_triang _ _)).
  apply (CReal_le_trans _ _ _ (CReal_plus_le_compat _ _ _ _ (Hn i n Hi (le_n n))
    (CReal_le_trans _ _ _ (CReal_abs_triang _ _) (CReal_plus_le_compat _ _ _ _ S L)))).
  rewrite <- !inject_Q_plus. apply inject_Q_le.
  assert (E1 : 1 # 4 * 2 ^ P == 2 ^ Z.neg P * (1 # 4)) by (rewrite pow2_neg; unfold Qeq; cbn [Qnum Qden Qmult]; lia).
  assert (E2 : 2 ^ (Z.neg P - 2) == 2 ^ Z.neg P * (1 # 4)) by (rewrite Qpower_minus_pos; reflexivity).
  pose proof (Qpower_2powneg_le_inv p) as B.
  assert (E3 : 2 ^ Z.neg P == 2 ^ Z.neg p * (1 # 2)) by (unfold P; change (Z.neg (p + 1)) with (Z.neg p - 1)%Z; rewrite Qpower_minus_pos; reflexivity).
  rewrite E1, E2, E3. pose proof (Qpower_0_lt 2 (Z.neg p) ltac:(lra)). lra.
Qed.

Definition creal_complete (x : nat -> CReal) (C : Un_cauchy_mod x) : { l : CReal & seq_cv x l } :=
  existT _ (CReal_from_cauchy x C) (from_cauchy_cv x C).

Definition CauchyReals : ConstructiveReals :=
  Build_ConstructiveReals
    CReal CRealLt CRealLtIsLinear CRealLtProp
    CRealLtEpsilon CRealLtForget CRealLtDisjunctEpsilon
    inject_Q creal_Q_lt lt_inject_Q
    CReal_plus CReal_opp CReal_mult
    inject_Q_plus inject_Q_mult
    CReal_isRing CReal_isRingExt (creal_Q_lt 0 1 ltac:(reflexivity))
    creal_plus_lt_compat_l CReal_plus_lt_reg_l
    CReal_mult_lt_0_compat
    CReal_inv CReal_inv_l CReal_inv_0_lt_compat
    creal_Q_dense Rup_pos CReal_abs CRealAbsLUB creal_complete.
