From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Psatz.
From Stdlib Require Import List.
From Stdlib Require Import ZArith.
Import ListNotations.
From Stdlib Require Import Setoid.
From Stdlib Require Import SetoidList.
From Stdlib Require Import Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals Reals.Abstract.ConstructiveAbs Reals.Abstract.ConstructiveMinMax Reals.Abstract.ConstructiveLimits.
Require Import tuple algebra.
Declare Scope algebra_scope.
Open Scope algebra_scope.
Declare Scope fun_scope.

(* The operations of the generic algorithms.  The reals (any R : ConstructiveReals),
   balls, intervals and rationals implement them. *)
Class RawFieldOps   `{RawRingWithOpp}  := {
      inject_Q : QArith_base.Q ->  A;
      abs : A -> A;
      max: A -> A -> A;
      inv_approx: A -> A;
      upper : A -> nat;
}.


#[global] Instance Q_setoid : @Setoid Q.
Proof.
  exists Qeq.
  apply Q_Setoid.
Defined.

(* The reals are a structure R : ConstructiveReals of the standard library.
   Their equality, ring operations and RawFieldOps are the ones of R.
   R is a class and these instances come first, so that in a section with
   `{R : ConstructiveReals} the operations of terms whose type is not yet known
   (as 0 in "setoid_replace 0 with ...") are found as the ones of R. *)
Existing Class ConstructiveReals.

(* The equality of the reals is CReq, sealed: tactics (rewrite with Proper lemmas)
   reduce the types of lemmas, and CReq would reduce to a conjunction. *)
Module Type RealEq.
  Parameter req : forall (R : ConstructiveReals), CRcarrier R -> CRcarrier R -> Prop.
  Parameter req_spec : forall R x y, req R x y <-> CReq R x y.
End RealEq.

Module Req : RealEq.
Definition req (R : ConstructiveReals) (x y : CRcarrier R) : Prop := CReq R x y.
Lemma req_spec R x y : req R x y <-> CReq R x y.
Proof. reflexivity. Qed.
End Req.

Section Reals.
Context `{R : ConstructiveReals}.
Local Open Scope ConstructiveReals.
Local Close Scope algebra_scope.

#[global] Instance CR_setoid : @Setoid (CRcarrier R) | 0.
Proof.
  exists (Req.req R). constructor.
  - intros x. apply Req.req_spec. reflexivity.
  - intros x y E. apply Req.req_spec. apply Req.req_spec in E. symmetry. exact E.
  - intros x y z E F. apply Req.req_spec. apply Req.req_spec in E, F. rewrite E. exact F.
Defined.

Lemma req_iff (x y : CRcarrier R) : x == y <-> CReq R x y.
Proof. apply Req.req_spec. Qed.

#[global] Instance CR_rawRing : (@RawRing (CRcarrier R) _) | 0.
Proof. constructor. apply 0. apply 1. apply CRplus. apply CRmult. Defined.

#[global] Instance CR_rawRingWithOpp : (@RawRingWithOpp (CRcarrier R) _ _) | 0.
Proof. constructor. apply CRopp. Defined.

(* a natural number above x *)
Definition CR_upper (x : CRcarrier R) : nat := Pos.to_nat (projT1 (CR_archimedean _ x)).

(* 1 / max(1, x) *)
Definition CR_inv_approx (x : CRcarrier R) : CRcarrier R.
Proof.
  assert (CRapart R (CRmax 1 x) (CR_of_Q R 0)).
  { right. apply (CRlt_le_trans _ _ _ (CRzero_lt_one R)). apply CRmax_l. }
  apply (CRinv R _ H).
Defined.

#[global] Instance CR_rawFieldOps : (@RawFieldOps (CRcarrier R) _ _ _) | 0.
Proof.
  constructor. apply (CR_of_Q R). apply (CRabs R). apply CRmax. apply CR_inv_approx. apply CR_upper.
Defined.

#[global] Instance CR_semiRing : SemiRing (A := (CRcarrier R)) | 0.
Proof.
  constructor; intros; rewrite ?req_iff; try reflexivity.
  - intros a b E c d F. apply req_iff in E, F. apply req_iff. simpl. rewrite E, F. reflexivity.
  - intros a b E c d F. apply req_iff in E, F. apply req_iff. simpl. rewrite E, F. reflexivity.
  - apply CRplus_assoc. - apply CRplus_comm. - apply CRplus_0_r. - apply CRmult_assoc.
  - apply CRmult_comm. - apply CRmult_0_r. - apply CRmult_1_r. - apply CRmult_plus_distr_l.
Defined.

#[global] Instance CR_ring : Ring (A := (CRcarrier R)) | 0.
Proof.
  constructor.
  - intros a b E. apply req_iff in E. apply req_iff. simpl. rewrite E. reflexivity.
  - intros. apply req_iff. apply CRplus_opp_r.
Defined.
End Reals.

(* the order of the reals; < is CRlt, a type *)
Infix "<=" := (CRle _).

Section RealLaws.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
Add Ring RRing : (ComRingTheory (A := A)).

Lemma le_refl (x : A) : x <= x.
Proof. apply CRle_refl. Qed.

Lemma le_anti_sym (x y : A) : x <= y -> y <= x -> x == y.
Proof. intros H1 H2. apply req_iff. split; auto. Qed.

Lemma le_trans (x y z : A) : x <= y -> y <= z -> x <= z.
Proof. apply CRle_trans. Qed.

#[global] Instance le_proper : Proper (equiv ==> equiv ==> equiv) (CRle R).
Proof.
  intros a b E c d F. apply req_iff in E, F. split; intros H.
  - apply (CRle_trans _ a); [apply E|]. apply (CRle_trans _ c); [exact H|apply F].
  - apply (CRle_trans _ b); [apply E|]. apply (CRle_trans _ d); [exact H|apply F].
Qed.

#[global] Instance injectQ_proper : Proper (SetoidClass.equiv ==> SetoidClass.equiv) (inject_Q (A := A)).
Proof. intros a b E. apply req_iff. apply CR_of_Q_morph. exact E. Qed.

Lemma Q0 : inject_Q 0%Q == (0 : A).
Proof. apply req_iff. reflexivity. Qed.

Lemma Q1 : inject_Q 1%Q == (1 : A).
Proof. apply req_iff. reflexivity. Qed.

Lemma Qplus x y : inject_Q (x + y)%Q == (inject_Q x + inject_Q y : A).
Proof. apply req_iff, CR_of_Q_plus. Qed.

Lemma Qmult x y : inject_Q (x * y)%Q == (inject_Q x * inject_Q y : A).
Proof. apply req_iff, CR_of_Q_mult. Qed.

Lemma Qneg x : inject_Q (- x)%Q == (- inject_Q x : A).
Proof. apply req_iff, CR_of_Q_opp. Qed.

Lemma Qinj x y : inject_Q x == (inject_Q y : A) -> (x == y)%Q.
Proof. intros E. apply req_iff in E. apply (eq_inject_Q (R := R)). exact E. Qed.

Lemma Qle x y : (x <= y)%Q -> inject_Q x <= (inject_Q y : A).
Proof. apply CR_of_Q_le. Qed.

Lemma Qle_of x y : inject_Q x <= (inject_Q y : A) -> (x <= y)%Q.
Proof. intros H. apply Qnot_lt_le. intros L. apply H. apply CR_of_Q_lt. exact L. Qed.

Lemma inject_Q_nonneg (q : Q) : QArith_base.Qle 0 q -> 0 <= (inject_Q q : A).
Proof. intros L. rewrite <- Q0. apply Qle; auto. Qed.

#[global] Instance max_proper : Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (max (A := A)).
Proof. intros a b E c d F. apply req_iff in E, F. apply req_iff. apply CRmax_morph; assumption. Qed.

#[global] Instance abs_proper : Proper (SetoidClass.equiv ==> SetoidClass.equiv) (abs (A := A)).
Proof. intros a b E. apply req_iff in E. apply req_iff. apply CRabs_morph. exact E. Qed.

Lemma abs_pos (x : A) : 0 <= x -> abs x == x.
Proof. intros H. apply req_iff, CRabs_right, H. Qed.

Lemma abs_neg (x : A) : x <= 0 -> abs x == - x.
Proof. intros H. apply req_iff, CRabs_left, H. Qed.

Lemma abs_mult (a b : A) : abs (a * b) == abs a * abs b.
Proof. apply req_iff, CRabs_mult. Qed.

Lemma abs_triangle (x y : A) : abs (x + y) <= abs x + abs y.
Proof. apply CRabs_triang. Qed.

Lemma abs_nonneg (a : A) : 0 <= abs a.
Proof. apply CRabs_pos. Qed.

Lemma abs_zero (x : A) : abs x == 0 <-> x == 0.
Proof.
  rewrite !req_iff. split; intros H.
  - destruct H as [_ H]. apply CRabs_def2 in H. destruct H as [H1 H2].
    rewrite CRopp_0 in H2. split; auto.
  - rewrite H. apply CRabs_right. apply CRle_refl.
Qed.

Lemma distinct_0_1 : ~ ((0 : A) == 1).
Proof. intros H. apply req_iff in H. apply eq_inject_Q in H. lra. Qed.

Lemma le_plus_compat (x y z : A) : x <= y -> x + z <= y + z.
Proof. apply CRplus_le_compat_r. Qed.

Lemma mul_pos_pos (x y : A) : 0 <= x -> 0 <= y -> 0 <= x * y.
Proof. apply CRmult_le_0_compat. Qed.

Lemma ntimes_inject n : ntimes n (1 : A) == inject_Q (inject_Z (Z.of_nat n)).
Proof.
  induction n; [reflexivity|]. change (ntimes (S n) (1 : A)) with ((1 : A) + ntimes n 1).
  rewrite IHn, Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus, Qplus.
  change (inject_Z 1) with 1%Q. rewrite Q1. ring.
Qed.

Lemma upper_spec (x : A) : x <= ntimes (upper x) 1.
Proof.
  rewrite ntimes_inject. unfold upper; simpl. unfold CR_upper.
  destruct (CR_archimedean _ x) as [n Hn]. simpl. rewrite positive_nat_Z. apply CRlt_asym. exact Hn.
Qed.

Lemma max_le_left (x y : A) : x <= max x y.
Proof. apply CRmax_l. Qed.

Lemma max_le_right (x y : A) : y <= max x y.
Proof. apply CRmax_r. Qed.

Lemma inv_approx_spec (x : A) : 1 <= x -> x * inv_approx x == 1.
Proof.
  intros. apply req_iff. simpl. unfold CR_inv_approx.
  rewrite CRinv_morph. 2: (apply CRmax_right; auto).
  apply CRinv_r.
  Unshelve. apply CRabs_appart_0.
  apply (CRlt_le_trans _ x). 2: apply CRle_abs.
  apply (CRlt_le_trans _ 1); auto. apply CRzero_lt_one.
Qed.

Lemma inv_approx_pos (x : A) : 1 <= x -> 0 <= inv_approx x.
Proof.
  intros. simpl. unfold CR_inv_approx.
  rewrite CRinv_morph. 2: (apply CRmax_right; auto).
  apply CRlt_asym. apply CRinv_0_lt_compat.
  apply (CRlt_le_trans _ 1); auto. apply CRzero_lt_one.
  Unshelve. apply CRabs_appart_0.
  apply (CRlt_le_trans _ x). 2: apply CRle_abs.
  apply (CRlt_le_trans _ 1); auto. apply CRzero_lt_one.
Qed.
(* x <= y is not (y < x), a negation; so <= is closed, and to prove u <= v one may
   assume x <= y or y <= x without excluded middle *)
Lemma le_closed (x y : A) : (forall eps, Qlt 0%Q eps -> x <= y + inject_Q eps) -> x <= y.
Proof.
  intros E Lt. simpl in Lt.
  destruct (CR_Q_dense R y x Lt) as [q1 [Y1 X1]].
  destruct (CR_Q_dense R y (CR_of_Q R q1) Y1) as [q0 [Y0 Q01]].
  assert (P : Qlt q0 q1) by (apply (lt_CR_of_Q R); exact Q01).
  apply (E (q1 - q0)%Q); [unfold Qminus; apply Qlt_minus_iff in P; exact P|]. simpl.
  apply (CRlt_le_trans _ (CR_of_Q R q0 + CR_of_Q R (q1 - q0))).
  - apply CRplus_lt_compat_r. exact Y0.
  - change (CR_of_Q R q0 + CR_of_Q R (q1 - q0) <= x)%ConstructiveReals.
    rewrite <- CR_of_Q_plus.
    apply (CRle_trans _ (CR_of_Q R q1)); [|apply CRlt_asym; exact X1].
    apply CR_of_Q_le. apply Qle_lteq. right. ring.
Qed.

Lemma le_cases (x y u v : A) : (x <= y -> u <= v) -> (y <= x -> u <= v) -> u <= v.
Proof.
  intros H1 H2 Lt. simpl in *.
  apply (H2 (fun Xy => H1 (fun Yx => CRlt_asym _ _ Xy Yx) Lt) Lt).
Qed.

Lemma le_abs (x : A) : x <= abs x.
Proof.
  apply (le_cases 0 x); intros X.
  - rewrite abs_pos; auto. apply le_refl.
  - apply (le_trans _ _ _ X). apply abs_nonneg.
Qed.

Lemma max_lub (x y z : A) : x <= z -> y <= z -> max x y <= z.
Proof. apply CRmax_lub. Qed.

End RealLaws.

(* Tactics (simpl, unfold, ...) must not unfold the operations of the reals into those
   of R, as they could not unfold the abstract operations of the earlier interface.
   Conversion and vm_compute still unfold them. *)
Global Opaque CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring.

Section OrderTheory.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
Add Ring TRing: (ComRingTheory (A := A)).

#[global] Instance CR_embedNat : EmbedNat (A := A).
Proof.
  exists (fun n => (inject_Q (inject_Z (Z.of_nat n)))).
  simpl;exact Q0.
  intros.
  rewrite Nat2Z.inj_succ.
  unfold Z.succ;rewrite inject_Z_plus.
  rewrite Qplus, Q1;ring.
Defined.

#[global] Instance ArchimedeanInvSn : Sn_invertible (A := A).
Proof.
  exists (fun n => (inject_Q (1 # (Pos.of_succ_nat n)))).
  intros.
  rewrite ntimes_spec.
  change (embNat (S n)) with (inject_Q (inject_Z (Z.of_nat (S n))) : A).
  ring_simplify.
  rewrite <-Qmult, <-Q1.
  unfold inject_Z.
  apply injectQ_proper.
  rewrite <-Qmult_frac_r.
  simpl.
  replace (Z.pos (Pos.of_succ_nat n)) with (1 * Z.pos (Pos.of_succ_nat n))%Z by lia.
  rewrite Qreduce_den_inject_Z_r.
  unfold inject_Z;reflexivity.
Defined.
Definition inv2 := inv_Sn 1%nat.

Lemma injectQ_inv : forall x, (not (x == 0)%Q) -> inject_Q (/ x)%Q * inject_Q x == (1 : A). 
Proof.
  intros.
  rewrite <-Qmult.
  rewrite Qmult_comm.
  rewrite Qmult_inv_r;auto.
  apply Q1.
Qed.
Lemma le_le_plus_le (a b c d : A): a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros.
  apply (le_trans _ _ _ (le_plus_compat _ _ _ H)).
  rewrite !(addC c).
  apply le_plus_compat;auto.
Qed.

Lemma le_opp (u v : A) : u <= v -> - v <= - u.
Proof.
  intros U. setoid_replace (- v) with (u + (- u - v)) by ring.
  setoid_replace (- u) with (v + (- u - v)) at 2 by ring. apply le_plus_compat. auto.
Qed.
Lemma le_iff_le0 (x y : A) : (x <= y) <-> (0 <= (y - x)).
Proof.
  split;intros.
  setoid_replace 0 with (x-x) by ring.
  apply le_plus_compat;auto.
  setoid_replace x with (0 + x ) by ring.
  setoid_replace y with ((y-x)+x) by ring.
  apply le_plus_compat;auto.
Qed.

Lemma mul_le_compat_pos {r r1 r2 : A} : 0 <= r -> r1 <= r2 -> r * r1 <= r * r2.
Proof.
  intros.
  apply le_iff_le0.
  setoid_replace (r*r2 - r*r1) with (r * (r2 - r1)) by ring.
  apply mul_pos_pos;auto.
  rewrite <-le_iff_le0;auto.
Qed.

Lemma mul_le_le_compat_pos {r1 r2 x y : A} : 0 <= r1 -> (0 <= x) -> r1 <= r2 -> x <= y -> r1 * x <= r2 * y.
Proof.
  intros.
  apply (le_trans _ _ _ (mul_le_compat_pos H H2 )).
  rewrite !(mulC _ y).
  apply mul_le_compat_pos;auto.
  apply (le_trans _ _ _ H0);auto.
Qed.

Lemma le_0_1 : (0 : A) <= 1.
Proof.
  rewrite <-Q0, <-Q1.
  apply Qle;auto.
  lra.
Qed.

Lemma embNatQ : forall n, embNat n == (inject_Q (inject_Z (Z.of_nat n)) : A).
Proof.
  intros;reflexivity.
Qed.

Lemma le_0_n n : (0 : A) <= (ntimes n 1).
Proof.
  rewrite ntimes_spec.
  rewrite mul1.
  rewrite embNatQ.
  rewrite <-Q0.
  apply Qle.
  replace 0%Q with (inject_Z 0%Z) by reflexivity.
  rewrite <-Zle_Qle.
  lia.
Qed.

Lemma lt_0_2 : (0 : A) <= (1+1).
Proof.
  setoid_replace (1+1 : A) with (ntimes 2 (1 : A)).
  apply le_0_n.
  simpl.
  ring.
Qed.

Lemma char0 : forall n, not ((ntimes (S n) (1 : A)) == 0).
Proof.
  intros.
  induction n;simpl;intros Hn.
  apply distinct_0_1;rewrite <-Hn; ring.
  contradict IHn.
  enough (ntimes (S n) 1 <= 0)by (apply le_anti_sym;auto;apply le_0_n).
  rewrite <- Hn.
  setoid_replace (ntimes (S n) 1) with (0 + ntimes (S n) 1) at 1 by ring.
  apply le_plus_compat.
  apply le_0_1.
Defined.


Lemma npow_pos : forall (x : A) n, (0 <= x) -> 0 <= npow x n.
Proof.
  intros.
  induction n.
  simpl;apply le_0_1.
  simpl.
  apply mul_pos_pos;auto.
Qed.

Lemma sum_le (f g : nat -> A) d : (forall i, (i < d)%nat -> (f i) <= (g i)) -> sum f d <= sum g d.
Proof.
  intros.
  induction d.
  unfold sum;simpl.
  apply le_refl.
  rewrite !sum_S.
  apply le_le_plus_le;auto.
Qed.

Lemma inv_Sn_pos n : (0 : A) <= inv_Sn n.
Proof.
  simpl.
  rewrite <-Q0.
  apply Qle.
  unfold QArith_base.Qle.
  simpl.
  lia.
Qed.
End OrderTheory.


Section RealProperties.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).

Definition fast_cauchy_neighboring (a : nat -> A) := forall n, abs (a (S n) - a n) <= npow inv2 (S n).
Add Ring ARing: (ComRingTheory (A := A)).

Lemma  opp_pos  (x y : A) : opp y <= opp x -> x <= y.
Proof.
  intros.
  setoid_replace x with (-y + (x + y)) by ring.
  setoid_replace y with (-x + (x + y) ) at 3 by ring.
  apply (le_plus_compat);apply H.
Qed.

(* Lemma abs_mult a b: abs (a * b) == abs a * abs b. *)
(* Proof. *)
(*   destruct (le_total a 0); destruct (le_total b 0). *)
(*   rewrite (norm_abs_neg _ H). *)
(*   rewrite (norm_abs_neg _ H0). *)
(*   ring_simplify. *)
(*   rewrite norm_abs; try reflexivity. *)
(*   setoid_replace (a * b) with (-a * - b) by ring. *)
(*   apply mul_pos_pos;apply opp_pos;ring_simplify;auto. *)
(*   rewrite (norm_abs_neg _ H). *)
(*   rewrite (norm_abs _ H0). *)
(*   rewrite norm_abs_neg; try ring. *)
(*   apply opp_pos. *)
(*   ring_simplify. *)
(*   apply mul_pos_pos;auto. *)
(*   apply opp_pos. *)
(*   ring_simplify;auto. *)
(*   rewrite (norm_abs_neg _ H0). *)
(*   rewrite (norm_abs _ H). *)
(*   rewrite norm_abs_neg; try ring. *)
(*   apply opp_pos. *)
(*   setoid_replace (-0) with 0 by ring. *)
(*   setoid_replace (-(a*b)) with (a * (-b)) by ring. *)
(*   apply mul_pos_pos;auto. *)
(*   apply opp_pos. *)
(*   ring_simplify;auto. *)
(*   rewrite !norm_abs; auto; try reflexivity. *)
(*   apply mul_pos_pos;auto. *)
(* Qed. *)

End RealProperties.


(* Limits of fast Cauchy sequences, from the completeness of R (CR_complete). *)
Section Completeness.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
Add Ring CRing : (ComRingTheory (A := A)).

Fixpoint two_pow (n : nat) : positive := match n with O => 1%positive | S n => (2 * two_pow n)%positive end.

Lemma npow_inv2 n : npow (inv2 : A) n == inject_Q (1 # two_pow n).
Proof.
  induction n; [apply req_iff; reflexivity|].
  change (npow (inv2 : A) (S n)) with (inv2 * npow (inv2 : A) n). rewrite IHn.
  change (inv2 : A) with (inject_Q (1 # 2) : A). rewrite <- Qmult. reflexivity.
Qed.

Lemma two_pow_ge n : (Z.of_nat n < Z.pos (two_pow n))%Z.
Proof. induction n; [simpl; lia|]. cbn [two_pow]. rewrite Pos2Z.inj_mul, Nat2Z.inj_succ. lia. Qed.

Lemma half_sum (t : positive) : Qeq ((1 # t~0) + (1 # t~0)) (1 # t).
Proof. rewrite Qinv_plus_distr. unfold Qeq. cbn [Qnum Qden]. rewrite Pos2Z.inj_xO. lia. Qed.

Lemma inv2_double n : npow (inv2 : A) (S n) + npow inv2 (S n) == npow inv2 n.
Proof. rewrite !npow_inv2, <- Qplus. apply injectQ_proper. exact (half_sum (two_pow n)). Qed.

Lemma abs_opp (x : A) : abs (- x) == abs x.
Proof.
  setoid_replace (- x) with (- (1) * x) by ring. rewrite abs_mult, abs_neg; [ring|].
  apply le_iff_le0. setoid_replace (0 - - (1) : A) with (1 : A) by ring. apply le_0_1.
Qed.

Lemma abs_minus_sym (x y : A) : abs (x - y) == abs (y - x).
Proof. apply req_iff. apply CRabs_minus_sym. Qed.

Lemma abs_dist_triangle (x y z : A) : abs (x - z) <= abs (x - y) + abs (y - z).
Proof. setoid_replace (x - z) with ((x - y) + (y - z)) by ring. apply abs_triangle. Qed.

Lemma minus_le (a b : A) : 0 <= b -> a - b <= a.
Proof.
  intros H. setoid_replace a with (a - b + b) at 2 by ring.
  setoid_replace (a - b) with (a - b + 0) at 1 by ring.
  rewrite (addC (a - b) 0), (addC (a - b) b). apply le_plus_compat. exact H.
Qed.

Variable xn : nat -> A.
Hypothesis fast : fast_cauchy_neighboring xn.

Lemma fast_tele n m : abs (xn (n + m) - xn n) <= npow inv2 n - npow inv2 (n + m).
Proof.
  induction m.
  - rewrite Nat.add_0_r. setoid_replace (xn n - xn n) with (0 : A) by ring.
    setoid_replace (npow (inv2 : A) n - npow inv2 n) with (0 : A) by ring.
    rewrite abs_pos; [apply le_refl|apply le_refl].
  - apply (le_trans _ _ _ (abs_dist_triangle _ (xn (n + m)) _)).
    rewrite Nat.add_succ_r.
    setoid_replace (npow (inv2 : A) n - npow inv2 (S (n + m)))
      with (npow (inv2 : A) (S (n + m)) + (npow inv2 n - npow inv2 (n + m))).
    + apply le_le_plus_le; [apply fast|exact IHm].
    + rewrite <- (inv2_double (n + m)). ring.
Qed.

Lemma fast_dist n i : (n <= i)%nat -> abs (xn i - xn n) <= npow inv2 n.
Proof.
  intros H. replace i with (n + (i - n))%nat by lia.
  apply (le_trans _ _ _ (fast_tele n (i - n))).
  apply minus_le. apply npow_pos, inv_Sn_pos.
Qed.

(* modulus 1 + p for 1/p *)
Lemma two_pow_Z n : Zpos (two_pow n) = (2 ^ Z.of_nat n)%Z.
Proof.
  induction n; [reflexivity|]. cbn [two_pow]. rewrite Pos2Z.inj_mul, IHn, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

(* the modulus is logarithmic in p: limits (CReal_from_cauchy) evaluate xn at it *)
Definition fast_cauchy : CR_cauchy R xn.
Proof.
  intros p. exists (S (Pos.to_nat (Pos.size p))). intros i j I J.
  change (abs (xn i - xn j) <= inject_Q (1 # p)).
  apply (le_trans _ _ _ (abs_dist_triangle _ (xn (S (Pos.to_nat (Pos.size p)))) _)).
  rewrite (abs_minus_sym (xn (S (Pos.to_nat (Pos.size p))))).
  apply (le_trans _ (npow inv2 (S (Pos.to_nat (Pos.size p))) + npow inv2 (S (Pos.to_nat (Pos.size p))))).
  - apply le_le_plus_le; apply fast_dist; auto.
  - rewrite npow_inv2, <- Qplus. apply Qle. rewrite Qinv_plus_distr.
    pose proof (Pos.size_gt p) as G. apply Pos2Z.pos_lt_pos in G. rewrite Pos2Z.inj_pow in G.
    unfold QArith_base.Qle. cbn [Qnum Qden two_pow]. rewrite Pos2Z.inj_mul, two_pow_Z, positive_nat_Z. lia.
Defined.

(* the limit of xn, with |x - xn n| <= 2^-n *)
Definition has_limit : { x : A | forall n, abs (x - xn n) <= npow inv2 n }.
Proof.
  destruct (CR_complete R xn fast_cauchy) as [l L].
  exists l. intros n.
  apply (CR_cv_bound_up (fun i => CRabs R (xn i - xn n)) _ _ n).
  - intros i I. exact (fast_dist n i I).
  - apply CR_cv_abs_cont. apply (CR_cv_plus xn (fun _ => - xn n)); [exact L|apply CR_cv_const].
Defined.
End Completeness.
