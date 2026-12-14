(* The Cauchy reals of the standard library with a completeness proof that computes.

   In CRealConstructive the field CR_complete is proved by Rcauchy_complete, which
   ends with Qed, so a limit cannot be evaluated.  Rcauchy_transparent is the same
   proof (copied from Stdlib.Reals.Cauchy.ConstructiveRcomplete) ending with Defined;
   its limit is CReal_from_cauchy.  CRealComputable is CRealConstructive with this
   proof as CR_complete; it has the same carrier and operations. *)
From Stdlib Require Import PeanoNat QArith_base Qabs Lia Lqa Qpower QExtra PosExtra.
From Stdlib Require Import ConstructiveReals ConstructiveCauchyReals ConstructiveCauchyRealsMult.
From Stdlib Require Import ConstructiveCauchyAbs ConstructiveRcomplete.
#[local] Open Scope CReal_scope.

Definition Rcauchy_transparent : forall (xn : nat -> CReal),
    Un_cauchy_mod xn
    -> { l : CReal  &  seq_cv xn l }.
Proof.
  intros xn cau.
  exists (CReal_from_cauchy xn cau).

  intro p.
  pose proof (CReal_cv_self' (CReal_from_cauchy xn cau) (Z.neg p - 1)%Z) as H.

  pose proof (cau (2*p)%positive) as [k cv].

  rewrite CReal_abs_minus_sym in H.
  unfold CReal_from_cauchy at 1 in H.
  rewrite CReal_red_seq in H.
  unfold CReal_from_cauchy_seq in H.
  remember (CReal_from_cauchy_cm (Z.neg p - 1))%positive as i'.
  destruct (cau (4 * 2 ^ i')%positive) as [i imaj].
  exists (max k i).

  intros j H0.
  setoid_replace (xn j - CReal_from_cauchy xn cau)
  with (xn j -  inject_Q (seq (xn i) (Z.neg i' - 2)%Z)
     + (inject_Q (seq (xn i) (Z.neg i' - 2)%Z) - CReal_from_cauchy xn cau)).
  2: ring.
  apply (CReal_le_trans _ _ _ (CReal_abs_triang _ _)).
  apply (CReal_le_trans _ (inject_Q (1#2*p) + inject_Q (1#2*p))).
  - apply CReal_plus_le_compat.
    2: { apply (CReal_le_trans _ _ _ H). apply inject_Q_le.
         rewrite Qpower_minus_pos.
         assert(forall (n:Z) (p q : positive), n#(p*q) == (n#p) * (1#q))%Q as Aux
             by ( intros; unfold Qeq, Qmult, Qnum, Qden; ring ); rewrite Aux; clear Aux.
         rewrite Qmult_comm; apply Qmult_le_l; [lra|].
         pose proof Qpower_2powneg_le_inv p.
         pose proof Qpower_0_lt 2 (Z.neg p)%Z; lra. }

    (* Use imaj to relate xn i and xn j *)
    specialize (imaj j i (Nat.le_trans _ _ _ (Nat.le_max_r _ _) H0) (Nat.le_refl _)).
    apply (CReal_le_trans _ (inject_Q (1 # 4 * p) + inject_Q (1 # 4 * p))).
    + setoid_replace (xn j - inject_Q (seq (xn i) (Z.neg i' - 2)))
        with (xn j - xn i + (xn i - inject_Q (seq (xn i) (Z.neg i' - 2)))).
      2: ring.
      apply (CReal_le_trans _ _ _ (CReal_abs_triang _ _)).
      apply CReal_plus_le_compat.
      * apply (CReal_le_trans _ _ _ imaj).
        rewrite Heqi'. change (Z.neg p - 1)%Z with (Z.neg (p + 1))%Z.
        unfold CReal_from_cauchy_cm.
        apply inject_Q_le.
        unfold Qle, Qnum, Qden.
        rewrite Z.mul_1_l, Z.mul_1_l.
        apply Pos2Z.pos_le_pos, Pos.mul_le_mono_l.
        pose proof Pospow_lin_le_2pow p.
        rewrite Pos.add_1_r, Pos.pow_succ_r.
        lia.
      * clear imaj.

        (* Use CReal_cv_self' to relate xn i and seq (xn i) (...) *)
        pose proof CReal_cv_self' (xn i) (Z.neg i' - 2).
        apply (CReal_le_trans _ _ _ H1).
        apply inject_Q_le.
        rewrite Heqi'. change (Z.neg p - 1)%Z with (Z.neg (p + 1))%Z.
        unfold CReal_from_cauchy_cm.
        change (Z.neg (p + 1))%Z with (Z.neg p - 1)%Z.
        ring_simplify (Z.neg p - 1 - 2)%Z.
        rewrite Qpower_minus_pos.
        assert(forall (n:Z) (p q : positive), n#(p*q) == (n#p) * (1#q))%Q as Aux
            by ( intros; unfold Qeq, Qmult, Qnum, Qden; ring ); rewrite Aux; clear Aux.
        pose proof Qpower_2powneg_le_inv p.
        pose proof Qpower_0_lt 2 (Z.neg p)%Z; lra.

    + (* Solve remaining aux goals *)
      rewrite <- inject_Q_plus. rewrite (inject_Q_morph _ (1#2*p)).
      * apply CRealLe_refl.
      * rewrite Qinv_plus_distr; reflexivity.
  - rewrite <- inject_Q_plus. rewrite (inject_Q_morph _ (1#p)).
    + apply CRealLe_refl.
    + rewrite Qinv_plus_distr; reflexivity.
Defined.


Definition CRealComplete_transparent (xn : nat -> CReal)
  (H : forall p : positive, {n : nat | forall i j : nat, (n <= i)%nat -> (n <= j)%nat ->
         CReal_abs (xn i + - xn j) <= inject_Q (1 # p)})
  : {l : CReal & forall p : positive, {n : nat | forall i : nat, (n <= i)%nat ->
         CReal_abs (xn i + - l) <= inject_Q (1 # p)}} :=
  let (l, cv) := Rcauchy_transparent xn H in existT _ l cv.

Definition CRealComputable : ConstructiveReals
  := Build_ConstructiveReals
       CReal CRealLt CRealLtIsLinear CRealLtProp
       CRealLtEpsilon CRealLtForget CRealLtDisjunctEpsilon
       inject_Q inject_Q_lt lt_inject_Q
       CReal_plus CReal_opp CReal_mult
       inject_Q_plus inject_Q_mult
       CReal_isRing CReal_isRingExt CRealLt_0_1
       CReal_plus_lt_compat_l CReal_plus_lt_reg_l
       CReal_mult_lt_0_compat
       CReal_inv CReal_inv_l CReal_inv_0_lt_compat
       CRealQ_dense Rup_pos CReal_abs CRealAbsLUB CRealComplete_transparent.
