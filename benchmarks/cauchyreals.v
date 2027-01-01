(* The Cauchy reals of the standard library (CRealConstructive) make some of the proofs opaque,
   so they do not compute inside Rocq.
   This file contains a copy of those ended with Defined instead of Qed, so that limits compute.
   Apart from that, all proofs are exact copies from the standard library
   https://github.com/rocq-prover/stdlib/tree/V9.2.0/theories/Reals/Cauchy

   Copyright INRIA, CNRS and contributors. This file is distributed under the terms of the
   GNU Lesser General Public License Version 2.1, unlike the rest of the repository. *)

From Stdlib Require Import ZArith QArith Qpower Qabs Lqa Lia.
From Stdlib Require Import Reals.Abstract.ConstructiveReals QExtra ConstructiveCauchyReals ConstructiveCauchyRealsMult ConstructiveCauchyAbs ConstructiveRcomplete.
Local Open Scope CReal_scope.

Lemma CRealLt_above : forall (x y : CReal),
    CRealLt x y
    -> { n : Z | forall p : Z,
          (p <= n)%Z -> (2 * 2 ^ n < seq y p - seq x p)%Q }.
Proof.
  intros x y [n maj].
  pose proof (CRealLt_aboveSig' x y n maj) as H.
  destruct (QarchimedeanExp2_Z (/ (seq y n - seq x n - (2 * 2 ^ n))))
    as [k kmaj].
  exists (Z.min (-k - 1) n)%Z; intros p Hp.
  apply H.
  lia.
Defined.

Lemma inject_Q_lt : forall q r : Q,
    Qlt q r -> inject_Q q < inject_Q r.
Proof.
  intros q r Hlt.
  destruct (QarchimedeanExp2_Z (/(r-q))) as [n Hn].
  rewrite Qinv_lt_contravar, Qinv_involutive, <- Qpower_opp in Hn.
  - exists (-n-1)%Z; cbn.
    rewrite Qpower_minus_pos; lra.
  - apply Qlt_shift_inv_l; lra.
  - apply Qpower_0_lt; lra.
Defined.

Lemma CReal_plus_lt_compat_l :
  forall x y z : CReal, y < z -> x + y < x + z.
Proof.
  intros  x y z Hlt.
  apply CRealLt_above in Hlt; destruct Hlt as [n Hapart]; exists n.
  unfold CReal_plus, CReal_plus_seq in Hapart |- *. do 2 rewrite CReal_red_seq.
  do 2 rewrite Qred_correct.
  specialize (Hapart (n-1)%Z ltac:(lia)).
  lra.
Defined.

Definition CRealQ_dense (a b : CReal)
  : a < b -> { q : Q  &  a < inject_Q q < b }.
Proof.
  (* Locate a and b at the index given by a<b,
     and pick the middle rational number. *)
  intros [p pmaj].
  exists ((seq a p + seq b p) * (1#2))%Q.
  split.
  - apply (CReal_le_lt_trans _ _ _ (inject_Q_compare a p)). apply inject_Q_lt.
    lra.
  - apply (CReal_plus_lt_reg_l (-b)).
    rewrite CReal_plus_opp_l.
    apply (CReal_plus_lt_reg_r
             (-inject_Q ((seq a p + seq b p) * (1 # 2)))).
    rewrite CReal_plus_assoc, CReal_plus_opp_r, CReal_plus_0_r, CReal_plus_0_l.
    rewrite <- opp_inject_Q.
    apply (CReal_le_lt_trans _ _ _ (inject_Q_compare (-b) p)). apply inject_Q_lt.
    destruct b as [bseq]; simpl in pmaj |- *.
    unfold CReal_opp_seq; rewrite CReal_red_seq.
    lra.
Defined.

Lemma Rcauchy_complete : forall (xn : nat -> CReal),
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

Lemma CRealComplete :  forall xn : nat -> CReal,
  (forall p : positive,
   {n : nat |
   forall i j : nat,
   (n <= i)%nat -> (n <= j)%nat -> (CReal_abs (xn i + - xn j)) <= (inject_Q (1 # p))}) ->
  {l : CReal &
  forall p : positive,
  {n : nat |
  forall i : nat, (n <= i)%nat -> (CReal_abs (xn i + - l)) <= (inject_Q (1 # p))}}.
Proof.
  intros. destruct (Rcauchy_complete xn) as [l cv].
  - intro p. destruct (H p) as [n a]. exists n. intros.
    exact (a i j H0 H1).
  - exists l. intros p. destruct (cv p).
    exists x. exact c.
Defined.

Definition CauchyReals : ConstructiveReals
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
       CRealQ_dense Rup_pos CReal_abs CRealAbsLUB CRealComplete.
