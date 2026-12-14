(* Real numbers as sequences of balls.

   A BReal is a sequence of balls (ball.v) in which ball k has working precision
   k, i.e. center m 2^-k and radius e 2^-k with 0 <= e <= 4, and any two balls
   overlap.  Its value toC x : RQ is the limit of the centers.  Equality and
   order of BReals are those of their values.

   Every operation computes its balls from balls of its arguments, without going
   through RQ: ball k of x + y is ball k + 2 of x plus ball k + 2 of y, rounded to
   precision k; products, abs, max, the inverse of max 1 x and limits are similar.
   An operation is built with mkB from its balls and the exact result of the
   operation on the values, together with a proof that this result lies in every
   ball.  By contains_eq the value of the new BReal is then that exact result
   (toC_mkB), so toC is a homomorphism and each law of the interface classes
   follows from the same law for RQ. *)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib.Reals Require Import ConstructiveCauchyReals ConstructiveCauchyAbs ConstructiveRcomplete.
From Stdlib.Reals.Abstract Require Import ConstructiveReals ConstructiveAbs.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean coqreals ball.

Lemma le_pow_log q : QArith_base.Qle q (2 ^ Z.log2_up (Qceiling q)).
Proof.
  apply (Qle_trans _ (QArith_base.inject_Z (Qceiling q))); [apply Qle_ceiling|].
  destruct (Z.lt_ge_cases 0 (Qceiling q)) as [L|L].
  - apply (Qle_trans _ (QArith_base.inject_Z (2 ^ Z.log2_up (Qceiling q)))).
    + rewrite <- Zle_Qle. apply Z.log2_up_le_pow2; lia.
    + rewrite Zpower_Qpower by apply Z.log2_up_nonneg. apply Qle_refl.
  - rewrite Z.log2_up_eqn0 by lia. change (2 ^ 0)%Q with (QArith_base.inject_Z 1). rewrite <- Zle_Qle. lia.
Qed.

Lemma Qabs_self_le q r r' : QArith_base.Qle r r' -> QArith_base.Qle (Qabs (q - q) + r) r'.
Proof. intros. assert (QArith_base.Qle (Qabs (q - q)) 0) by (apply Qabs_Qle_condition; lra). lra. Qed.

Lemma pow2_pos k : Qlt 0 (2 ^ k).
Proof. apply Qpower_0_lt. reflexivity. Qed.

(* two approximations of the same point are close *)
Section Dist.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := A)).
Local Open Scope algebra_scope.

Lemma near_dist x c1 r1 c2 r2 :
  near x c1 r1 -> near x c2 r2 -> inject_Q (Qabs (c1 - c2)) <= inject_Q (r1 + r2).
Proof.
  unfold near. intros N1 N2.
  rewrite <- abs_inject_Q, inject_Q_minus, archimedean.Qplus, addC.
  setoid_replace (inject_Q c1 - inject_Q c2) with ((x - inject_Q c2) + - (x - inject_Q c1)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp. apply le_le_plus_le; auto.
Qed.
End Dist.

(* 2^k as a positive *)
Definition pw (k : nat) : positive := Z.to_pos (Z.shiftl 1 (Z.of_nat k)).

Lemma pw_spec k : Zpos (pw k) = (2 ^ Z.of_nat k)%Z.
Proof.
  unfold pw. rewrite Z.shiftl_1_l. apply Z2Pos.id. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma pw_add k j : Zpos (pw (k + j)) = (Zpos (pw k) * Zpos (pw j))%Z.
Proof. rewrite !pw_spec, Nat2Z.inj_add. apply Z.pow_add_r; lia. Qed.

Lemma pw_Qpower k : Qeq (Qmake 1 (pw k)) (2 ^ (- Z.of_nat k)).
Proof.
  change (2 : Q) with (QArith_base.inject_Z 2).
  rewrite Qpower_opp, <- Zpower_Qpower by lia. rewrite <- pw_spec. reflexivity.
Qed.

(* center and radius of a ball at working precision k *)
Definition ball_center k (b : ball) : Q := Qmake (m b) (pw k).
Definition ball_radius k (b : ball) : Q := Qmake (e b) (pw k).

Record BReal := mkBReal {
  bs : nat -> ball;
  (* a bound on the centers, computed once when the real is built (see m_bound) *)
  mbound : Z;
  mbound_eq : mbound = (Z.abs (m (bs 0)) + 8)%Z;
  bs_e : forall k, (0 <= e (bs k) <= 4)%Z;
  bs_overlap : forall k l,
    QArith_base.Qle (Qabs (ball_center k (bs k) - ball_center l (bs l))) (ball_radius k (bs k) + ball_radius l (bs l)) }.

(* the real v lies in every ball of f *)
Definition contains (v : RQ) (f : nat -> ball) := forall k, inb (Z.of_nat k) v (f k).

Lemma overlap_of v f : contains v f ->
  forall k l, QArith_base.Qle (Qabs (ball_center k (f k) - ball_center l (f l))) (ball_radius k (f k) + ball_radius l (f l)).
Proof.
  intros C k l. destruct (C k) as [_ N1]. destruct (C l) as [_ N2].
  apply (Qle_of (R := CRealConstructive)). exact (near_dist _ _ _ _ _ N1 N2).
Qed.

Definition mkB (f : nat -> ball) (He : forall k, (0 <= e (f k) <= 4)%Z) (v : RQ) (Hv : contains v f) : BReal :=
  let mb := (Z.abs (m (f 0%nat)) + 8)%Z in mkBReal f mb (eq_refl mb) He (overlap_of v f Hv).

(* rounding a ball from precision k + j to precision k *)
Definition round (j : nat) (b : ball) : ball :=
  B (shr (Z.of_nat j) (m b)) (shr_up (Z.of_nat j) (e b) + 1).

Lemma inb_round k j (v : RQ) b : inb (Z.of_nat (k + j)) v b -> inb (Z.of_nat k) v (round j b).
Proof.
  intros [E N]. assert (J : (0 <= Z.of_nat j)%Z) by lia.
  pose proof (shr_spec (Z.of_nat j) J (m b)) as [S1 S2].
  pose proof (shr_up_spec (Z.of_nat j) J (e b)) as U.
  rewrite Z.shiftl_1_l in S1, S2, U. rewrite <- pw_spec in S1, S2, U.
  set (s := shr (Z.of_nat j) (m b)) in *. set (u := shr_up (Z.of_nat j) (e b)) in *.
  split; [simpl; pose proof (Pos2Z.is_pos (pw j)); nia|].
  apply (near_weaken _ _ _ _ _ N). fold (pw (k + j)). fold (pw k). simpl m. simpl e.
  pose proof (pw_add k j) as A. pose proof (Pos2Z.is_pos (pw k)). pose proof (Pos2Z.is_pos (pw j)).
  unfold QArith_base.Qle, QArith_base.Qplus, Qminus, Qopp, Qabs. simpl. rewrite !Pos2Z.inj_mul, A.
  set (pk := Zpos (pw k)) in *. set (pj := Zpos (pw j)) in *.
  assert (D : (0 <= m b * pk + - s * (pk * pj) < pk * pj)%Z) by nia.
  fold s u. rewrite (Z.abs_eq (m b * pk + - s * (pk * pj))) by lia. nia.
Qed.

(* the overlap of two balls of a BReal, as an inequality of integers *)
Lemma overlap_Z (x : BReal) k l :
  (Z.abs (m (bs x k) * Zpos (pw l) - m (bs x l) * Zpos (pw k))
   <= e (bs x k) * Zpos (pw l) + e (bs x l) * Zpos (pw k))%Z.
Proof.
  pose proof (bs_overlap x k l) as O.
  unfold QArith_base.Qle, ball_center, ball_radius, Qminus, QArith_base.Qplus, Qopp, Qabs in O. simpl in O.
  rewrite !Pos2Z.inj_mul in O.
  pose proof (Pos2Z.is_pos (pw k)). pose proof (Pos2Z.is_pos (pw l)).
  set (pk := Zpos (pw k)) in *. set (pl := Zpos (pw l)) in *.
  apply (Z.mul_le_mono_pos_r _ _ (pk * pl)); [nia|]. lia.
Qed.

Section ToC.
Local Open Scope algebra_scope.

(* the centers of the balls of x, as reals *)
Definition centers (x : BReal) (n : nat) : RQ := inject_Q (ball_center (n + 4) (bs x (n + 4))).

Lemma centers_fast x : fast_cauchy_neighboring (centers x).
Proof.
  intros n. unfold centers. rewrite inv2_npow_spec, <- inject_Q_minus, abs_inject_Q.
  apply archimedean.Qle. rewrite <- pw_Qpower.
  replace (n + 4)%nat with (S n + 3)%nat by lia.
  pose proof (overlap_Z x (S n + 4) (S n + 3)) as O.
  pose proof (bs_e x (S n + 4)). pose proof (bs_e x (S n + 3)).
  pose proof (pw_add (S n) 4) as P4. pose proof (pw_add (S n) 3) as P3.
  change (Zpos (pw 3)) with 8%Z in *. change (Zpos (pw 4)) with 16%Z in *.
  unfold ball_center. set (a := bs x (S n + 4)) in *. set (b := bs x (S n + 3)) in *.
  set (q4 := pw (S n + 4)) in *. set (q3 := pw (S n + 3)) in *. set (q := pw (S n)) in *.
  unfold QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp, Qabs. simpl Qnum; simpl Qden. rewrite !Pos2Z.inj_mul.
  rewrite P4, P3 in *. pose proof (Pos2Z.is_pos q). nia.
Qed.

(* the value of x: the limit of its centers *)
Definition toC (x : BReal) : RQ := proj1_sig (has_limit (centers x) (centers_fast x)).

Lemma toC_spec x n : abs (toC x - centers x n) <= npow inv2 n.
Proof. exact (proj2_sig (has_limit (centers x) (centers_fast x)) n). Qed.
End ToC.

(* a level n with 2^-n <= eps, computed from eps *)
Definition pw_level (eps : Q) : nat := Z.to_nat (Z.log2_up (Qceiling (/ eps))).

Lemma pw_level_spec eps : Qlt 0 eps -> QArith_base.Qle (1 # pw (pw_level eps)) eps.
Proof.
  intros E. unfold pw_level.
  pose proof (le_pow_log (/ eps)) as L.
  rewrite pw_Qpower, Z2Nat.id by apply Z.log2_up_nonneg.
  set (j := Z.log2_up (Qceiling (/ eps))) in *.
  rewrite Qpower_opp. pose proof (pow2_pos j) as H.
  apply (Qmult_le_r _ _ (2 ^ j)); auto.
  rewrite (Qmult_comm (/ _)), Qmult_inv_r by (intros Z; rewrite Z in H; discriminate).
  apply (Qmult_le_l _ _ eps) in L; auto. rewrite Qmult_inv_r in L by (intros Z; rewrite Z in E; discriminate). lra.
Qed.

Definition small_pw eps (E : Qlt 0 eps) : { n | QArith_base.Qle (1 # pw n) eps } :=
  exist _ (pw_level eps) (pw_level_spec eps E).

Lemma pw_quarter n : Qeq (4 # pw (n + 4)) ((1 # pw n) * (1 # 4)).
Proof.
  unfold Qeq, QArith_base.Qmult. simpl Qnum; simpl Qden. rewrite Pos2Z.inj_mul, pw_add. change (Zpos (pw 4)) with 16%Z. lia.
Qed.

Lemma radius_le (x : BReal) k : QArith_base.Qle (ball_radius k (bs x k)) (4 # pw k).
Proof. pose proof (bs_e x k). unfold QArith_base.Qle, ball_radius. simpl. nia. Qed.

Section Values.
Local Open Scope algebra_scope.
Add Ring RQRing : (ComRingTheory (A := RQ)).

Lemma near_closed (v : RQ) c r : (forall eps, Qlt 0 eps -> near v c (r + eps)) -> near v c r.
Proof.
  intros N. apply le_closed. intros eps E. rewrite <- archimedean.Qplus. apply N; auto.
Qed.

(* toC x lies in every ball of x *)
Lemma contains_toC x : contains (toC x) (bs x).
Proof.
  intros k. split; [apply bs_e|]. apply near_closed. intros eps E.
  destruct (small_pw (eps * (1 # 2))) as [n Hn]; [lra|].
  assert (T : near (toC x) (ball_center (n + 4) (bs x (n + 4))) (1 # pw n)).
  { unfold near. pose proof (toC_spec x n) as T. rewrite inv2_npow_spec in T.
    rewrite pw_Qpower. exact T. }
  apply (near_weaken _ _ _ _ _ T).
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k). fold (ball_center k (bs x k)) (ball_radius k (bs x k)).
  pose proof (bs_overlap x (n + 4) k) as O. pose proof (radius_le x (n + 4)) as R.
  rewrite pw_quarter in R. lra.
Qed.

Lemma near_twice (u v : RQ) c r : near u c r -> near v c r -> abs (u - v) <= inject_Q (r + r).
Proof.
  unfold near. intros N1 N2. rewrite archimedean.Qplus.
  setoid_replace (u - v) with ((u - inject_Q c) + - (v - inject_Q c)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp. apply le_le_plus_le; auto.
Qed.

(* two reals in every ball of a sequence with radii <= 4 2^-k are equal *)
Lemma contains_eq u v f : (forall k, (e (f k) <= 4)%Z) -> contains u f -> contains v f -> u == v.
Proof.
  intros He Cu Cv.
  assert (A0 : abs (u - v) <= 0).
  { rewrite <- Q0. apply le_closed. intros eps E. rewrite <- archimedean.Qplus.
    destruct (small_pw (eps * (1 # 8))) as [k Hk]; [lra|].
    destruct (Cu k) as [_ Nu]. destruct (Cv k) as [_ Nv].
    apply (le_trans _ _ _ (near_twice _ _ _ _ Nu Nv)). apply archimedean.Qle.
    assert (R : QArith_base.Qle (e (f k) # pw k) ((1 # pw k) * 4)).
    { pose proof (He k). unfold QArith_base.Qle, QArith_base.Qmult. simpl. nia. }
    change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k). lra. }
  assert (Z0 : abs (u - v) == 0) by (apply le_anti_sym; auto; apply abs_nonneg).
  apply (proj1 (abs_zero _)) in Z0. setoid_replace u with ((u - v) + v) by ring. rewrite Z0. ring.
Qed.

(* the value of x is any real that lies in every ball of x *)
Lemma toC_contains x v : contains v (bs x) -> toC x == v.
Proof. intros C. apply (contains_eq _ _ (bs x)); auto. intros k. apply bs_e. apply contains_toC. Qed.

Lemma toC_mkB f He v Hv : toC (mkB f He v Hv) == v.
Proof. apply (contains_eq _ _ f); auto. intros k. apply He. apply (contains_toC (mkB f He v Hv)). Qed.
End Values.

(* rounding bounds *)
Lemma shr_up_bounds j x : (0 <= x)%Z ->
  (0 <= shr_up (Z.of_nat j) x /\ Zpos (pw j) * shr_up (Z.of_nat j) x < x + Zpos (pw j))%Z.
Proof.
  intros X. assert (J : (0 <= Z.of_nat j)%Z) by lia.
  pose proof (shr_up_spec (Z.of_nat j) J x) as U. pose proof (shr_spec (Z.of_nat j) J (- x)) as [_ S].
  rewrite Z.shiftl_1_l, <- pw_spec in U, S. pose proof (Pos2Z.is_pos (pw j)).
  unfold shr_up, shr in *. split; nia.
Qed.

Lemma round_e j b : (0 <= e b)%Z -> (e b <= 3 * Zpos (pw j))%Z -> (0 <= e (round j b) <= 4)%Z.
Proof.
  intros E0 E1. destruct (shr_up_bounds j (e b) E0) as [U0 U1]. simpl. nia.
Qed.


Lemma m_bound x k : (Z.abs (m (bs x k)) <= mbound x * Zpos (pw k))%Z.
Proof.
  pose proof (overlap_Z x k 0) as O. change (Zpos (pw 0)) with 1%Z in O.
  pose proof (bs_e x k). pose proof (bs_e x 0). pose proof (Pos2Z.is_pos (pw k)).
  rewrite mbound_eq. nia.
Qed.

Lemma mbound_pos x : (8 <= mbound x)%Z.
Proof. rewrite mbound_eq. lia. Qed.

(* extra precision for a product *)
Definition mulj (x y : BReal) : nat := Z.to_nat (Z.log2_up (mbound x + mbound y)).

Lemma mulj_spec x y : (mbound x + mbound y <= Zpos (pw (mulj x y)))%Z.
Proof.
  unfold mulj. rewrite pw_spec, Z2Nat.id by apply Z.log2_up_nonneg.
  apply Z.log2_up_spec. pose proof (mbound_pos x). pose proof (mbound_pos y). lia.
Qed.

Section Ops.
Local Open Scope algebra_scope.
Add Ring RQRing2 : (ComRingTheory (A := RQ)).

Lemma contains_round j (v : RQ) g : (forall k, inb (Z.of_nat (k + j)) v (g k)) ->
  contains v (fun k => round j (g k)).
Proof. intros G k. apply inb_round, G. Qed.

Definition czero : BReal :=
  mkB (fun _ => bzero) (fun _ => conj (Z.le_refl 0) (Zle_0_pos 4)) 0
    (fun k => inb_zero (Z.of_nat k)).

Lemma one_e k : (0 <= e (bone (Z.of_nat k)) <= 4)%Z.
Proof. simpl. lia. Qed.
Lemma one_in : contains 1 (fun k => bone (Z.of_nat k)).
Proof. intros k. apply inb_one. lia. Qed.
Definition cone : BReal := mkB _ one_e 1 one_in.

Lemma ofQ_e q k : (0 <= e (of_Q (Z.of_nat k) q) <= 4)%Z.
Proof. simpl. lia. Qed.
Lemma ofQ_in q : contains (inject_Q q) (fun k => of_Q (Z.of_nat k) q).
Proof. intros k. apply inb_of_Q. lia. Qed.
Definition cinject_Q (q : Q) : BReal := mkB _ (ofQ_e q) (inject_Q q) (ofQ_in q).

Lemma add_e x y k : (0 <= e (round 2 (badd (bs x (k + 2)) (bs y (k + 2)))) <= 4)%Z.
Proof.
  pose proof (bs_e x (k + 2)). pose proof (bs_e y (k + 2)).
  apply round_e; simpl; change (Zpos (pw 2)) with 4%Z; lia.
Qed.
Lemma add_in x y : contains (toC x + toC y) (fun k => round 2 (badd (bs x (k + 2)) (bs y (k + 2)))).
Proof. apply contains_round. intros k. apply inb_add; apply contains_toC. Qed.
Definition cadd x y : BReal := mkB _ (add_e x y) _ (add_in x y).

Lemma opp_e x k : (0 <= e (bneg (bs x k)) <= 4)%Z.
Proof. apply (bs_e x k). Qed.
Lemma opp_in x : contains (- toC x) (fun k => bneg (bs x k)).
Proof. intros k. apply inb_neg, contains_toC. Qed.
Definition copp x : BReal := mkB _ (opp_e x) _ (opp_in x).

Definition mulball x y k :=
  let K := (k + (mulj x y + 3))%nat in
  round (mulj x y + 3) (bmul (Z.of_nat K) (bs x K) (bs y K)).

Lemma mul_e x y k : (0 <= e (mulball x y k) <= 4)%Z.
Proof.
  unfold mulball. set (j := mulj x y). set (K := (k + (j + 3))%nat).
  pose proof (bs_e x K). pose proof (bs_e y K). pose proof (m_bound x K). pose proof (m_bound y K).
  pose proof (mulj_spec x y) as J. fold j in J. pose proof (mbound_pos x). pose proof (mbound_pos y).
  set (a := bs x K) in *. set (b := bs y K) in *.
  set (s := (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)%Z).
  assert (S0 : (0 <= s)%Z) by (unfold s; nia).
  destruct (shr_up_bounds K s S0) as [U0 U1].
  pose proof (Pos2Z.is_pos (pw K)).
  assert (U2 : (shr_up (Z.of_nat K) s <= 4 * (mbound x + mbound y) + 16)%Z).
  { assert (s <= (4 * (mbound x + mbound y) + 16) * Zpos (pw K))%Z by (unfold s; nia). nia. }
  apply round_e; simpl e; fold s; [lia|]. rewrite pw_add. change (Zpos (pw 3)) with 8%Z. lia.
Qed.

Lemma mul_in x y : contains (toC x * toC y) (mulball x y).
Proof.
  unfold mulball. apply (contains_round _ _ (fun k => bmul (Z.of_nat (k + (mulj x y + 3))) _ _)).
  intros k. apply inb_mul; [lia| |]; apply contains_toC.
Qed.
Definition cmul x y : BReal := mkB _ (mul_e x y) _ (mul_in x y).
End Ops.

Section MoreOps.
Local Open Scope algebra_scope.
Add Ring RQRing3 : (ComRingTheory (A := RQ)).

Lemma le_minus_l (x y z : RQ) : x <= y + z -> x - z <= y.
Proof.
  intros H. apply (le_plus_compat _ _ (- z)) in H.
  setoid_replace (y + z + - z) with y in H by ring. exact H.
Qed.

Lemma abs_reverse (a b : RQ) : abs (abs a - abs b) <= abs (a - b).
Proof.
  assert (L1 : abs a - abs b <= abs (a - b)).
  { apply le_minus_l. setoid_replace a with ((a - b) + b) at 1 by ring. apply abs_triangle. }
  assert (L2 : abs b - abs a <= abs (a - b)).
  { apply le_minus_l. setoid_replace (a - b) with (- (b - a)) by ring. rewrite abs_opp.
    setoid_replace b with ((b - a) + a) at 1 by ring. apply abs_triangle. }
  apply CRabs_le. split; [|exact L1].
  apply (le_plus_compat _ _ (abs a - abs b - abs (a - b))) in L2.
  setoid_replace (abs b - abs a + (abs a - abs b - abs (a - b))) with (- abs (a - b)) in L2 by ring.
  setoid_replace (abs (a - b) + (abs a - abs b - abs (a - b))) with (abs a - abs b) in L2 by ring.
  exact L2.
Qed.

Lemma inb_abs w (v : RQ) b : inb w v b -> inb w (abs v) (babs b).
Proof.
  intros [E N]. split; auto. unfold near in *. simpl m. simpl e.
  change (Z.abs (m b) # ?p) with (Qabs (m b # p)). rewrite <- abs_inject_Q.
  apply (le_trans _ _ _ (abs_reverse _ _)). exact N.
Qed.

Lemma abs_e x k : (0 <= e (babs (bs x k)) <= 4)%Z.
Proof. apply (bs_e x k). Qed.
Lemma abs_in x : contains (abs (toC x)) (fun k => babs (bs x k)).
Proof. intros k. apply inb_abs, contains_toC. Qed.
Definition cabs x : BReal := mkB _ (abs_e x) _ (abs_in x).

Lemma half_pw k a : Qeq (a # pw (k + 1)) ((a # pw k) * (1 # 2)).
Proof.
  unfold Qeq, QArith_base.Qmult. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul, pw_add. change (Zpos (pw 1)) with 2%Z. lia.
Qed.

(* the balls of v, read at one more bit of precision, are balls of v / 2 *)
Lemma inb_half k (v : RQ) b : inb (Z.of_nat k) v b -> inb (Z.of_nat (k + 1)) (v * inject_Q (1 # 2)) b.
Proof.
  intros [E N]. split; auto.
  assert (H2 : near (inject_Q (1 # 2) : RQ) (1 # 2) 0) by (apply near_inject_Q; unfold QArith_base.Qle; simpl; lia).
  apply (near_weaken _ _ _ _ _ (near_mul _ _ _ _ _ _ N H2)).
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k).
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat (k + 1)))) with (pw (k + 1)).
  rewrite !half_pw. apply Qabs_self_le. rewrite !Qmult_0_r. change (Qabs (1 # 2)) with (1 # 2). lra.
Qed.

Lemma half_e x k : (0 <= e (round 1 (bs x k)) <= 4)%Z.
Proof. pose proof (bs_e x k). apply round_e; change (Zpos (pw 1)) with 2%Z; lia. Qed.
Lemma half_in x : contains (toC x * inject_Q (1 # 2)) (fun k => round 1 (bs x k)).
Proof. apply contains_round. intros k. apply inb_half, contains_toC. Qed.
Definition chalf x : BReal := mkB _ (half_e x) _ (half_in x).

Definition cmax x y : BReal := chalf (cadd (cadd x y) (cabs (cadd y (copp x)))).

(* the balls of a CReal, from its rational approximations *)
Definition ofC_ball (c : RQ) (k : nat) : ball :=
  B (m (of_Q (Z.of_nat k) (seq c (- Z.of_nat k - 1)))) 2.

Lemma ofC_e c k : (0 <= e (ofC_ball c k) <= 4)%Z.
Proof. simpl. lia. Qed.

Lemma ofC_in c : contains c (ofC_ball c).
Proof.
  intros k. split; [simpl; lia|].
  assert (N : near c (seq c (- Z.of_nat k - 1)) (2 ^ (- Z.of_nat k - 1))) by apply CReal_cv_self'.
  apply (near_weaken _ _ _ _ _ N).
  pose proof (of_Q_round (Z.of_nat k) (Nat2Z.is_nonneg k) (seq c (- Z.of_nat k - 1))) as R.
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k) in *.
  assert (P : Qeq (2 ^ (- Z.of_nat k - 1)) ((1 # pw k) * (1 # 2))).
  { replace (- Z.of_nat k - 1)%Z with (- Z.of_nat (k + 1))%Z by lia. rewrite <- pw_Qpower.
    unfold Qeq, QArith_base.Qmult. simpl Qnum; simpl Qden. rewrite Pos2Z.inj_mul, pw_add. change (Zpos (pw 1)) with 2%Z. lia. }
  rewrite P. cbn [m e ofC_ball of_Q].
  assert (T : Qeq (2 # pw k) ((1 # pw k) + (1 # pw k))).
  { unfold Qeq, QArith_base.Qplus. simpl Qnum; simpl Qden. rewrite Pos2Z.inj_mul. lia. }
  rewrite T. pose proof (Qle_refl (1 # pw k)). 
  assert (QArith_base.Qle 0 (1 # pw k)) by (unfold QArith_base.Qle; simpl; lia). lra.
Qed.
Definition cofC (c : RQ) : BReal := mkB _ (ofC_e c) c (ofC_in c).

End MoreOps.

(* toC is a homomorphism *)
Section Hom.
Local Open Scope algebra_scope.
Add Ring RQRing4 : (ComRingTheory (A := RQ)).

Lemma toC_zero : toC czero == 0.            Proof. apply toC_mkB. Qed.
Lemma toC_one : toC cone == 1.              Proof. apply toC_mkB. Qed.
Lemma toC_inject_Q q : toC (cinject_Q q) == inject_Q q. Proof. apply toC_mkB. Qed.
Lemma toC_add x y : toC (cadd x y) == toC x + toC y. Proof. apply toC_mkB. Qed.
Lemma toC_opp x : toC (copp x) == - toC x.  Proof. apply toC_mkB. Qed.
Lemma toC_mul x y : toC (cmul x y) == toC x * toC y. Proof. apply toC_mkB. Qed.
Lemma toC_abs x : toC (cabs x) == abs (toC x). Proof. apply toC_mkB. Qed.
Lemma toC_half x : toC (chalf x) == toC x * inject_Q (1 # 2). Proof. apply toC_mkB. Qed.
Lemma toC_ofC c : toC (cofC c) == c.        Proof. apply toC_mkB. Qed.

Lemma toC_max x y : toC (cmax x y) == (toC x + toC y + abs (toC y - toC x)) * inject_Q (1 # 2).
Proof. unfold cmax. rewrite toC_half, !toC_add, toC_abs, toC_add, toC_opp. reflexivity. Qed.

Lemma half_twice (u : RQ) : (u + u) * inject_Q (1 # 2) == u.
Proof.
  setoid_replace ((u + u) * inject_Q (1 # 2)) with (u * inject_Q ((1 + 1) * (1 # 2))).
  - setoid_replace ((1 + 1) * (1 # 2))%Q with 1%Q by reflexivity. rewrite Q1. ring.
  - rewrite archimedean.Qmult, archimedean.Qplus, Q1. ring.
Qed.

Lemma half_mono (u v : RQ) : u <= v -> u * inject_Q (1 # 2) <= v * inject_Q (1 # 2).
Proof.
  intros H. rewrite !(mulC _ (inject_Q _)). apply mul_le_compat_pos; auto.
  rewrite <- Q0. apply archimedean.Qle. unfold QArith_base.Qle. simpl. lia.
Qed.

Lemma max_left (u v : RQ) : u <= (u + v + abs (v - u)) * inject_Q (1 # 2).
Proof.
  rewrite <- (half_twice u) at 1. apply half_mono.
  setoid_replace (u + u) with (u + v + (u - v)) by ring.
  rewrite !(addC (u + v)). apply le_plus_compat.
  setoid_replace (v - u) with (- (u - v)) by ring. rewrite abs_opp. apply CRle_abs.
Qed.

End Hom.

(* inverse of y >= 1: ball k is 1/c rounded, for the center c of ball k + 3 of y *)
Definition invball (y : BReal) (k : nat) : ball :=
  B (m (of_Q (Z.of_nat k) (/ ball_center (k + 3) (bs y (k + 3)%nat)))) 2.

Section Inv.
Local Open Scope algebra_scope.
Add Ring RQRing6 : (ComRingTheory (A := RQ)).

Lemma inv_e y k : (0 <= e (invball y k) <= 4)%Z.
Proof. simpl. lia. Qed.

Lemma inv_near (Y I : RQ) c r : 1 <= Y -> Y * I == 1 -> 0 <= I -> near Y c r ->
  QArith_base.Qle (1 # 2) c -> near I (/ c) (2 * r).
Proof.
  intros Y1 YI I0 N C. unfold near in *.
  assert (C0 : ~ Qeq c 0) by (intros Z; lra).
  assert (IC : inject_Q (/ c) * inject_Q c == (1 : RQ)) by (apply injectQ_inv; auto).
  assert (I1 : I <= 1).
  { setoid_replace I with (I * 1) at 1 by ring. rewrite <- YI at 2. rewrite (mulC Y).
    apply mul_le_compat_pos; auto. }
  assert (Ci : QArith_base.Qle 0 (/ c)) by (apply Qinv_le_0_compat; lra).
  assert (Ci2 : QArith_base.Qle (/ c) 2).
  { apply (Qmult_le_r _ _ c); [lra|]. rewrite (Qmult_comm (/ c)), Qmult_inv_r by auto. lra. }
  setoid_replace (I - inject_Q (/ c)) with (I * (inject_Q (/ c) * (inject_Q c - Y))).
  2: { setoid_replace (I * (inject_Q (/ c) * (inject_Q c - Y))) with
         (I * (inject_Q (/ c) * inject_Q c) - inject_Q (/ c) * (Y * I)) by ring.
       rewrite IC, YI. ring. }
  rewrite abs_mult, abs_mult, abs_pos by auto. rewrite abs_inject_Q, Qabs_pos by auto.
  setoid_replace (inject_Q c - Y) with (- (Y - inject_Q c)) by ring. rewrite abs_opp.
  apply (le_trans _ (1 * (inject_Q (/ c) * abs (Y - inject_Q c)))).
  - rewrite !(mulC _ (inject_Q (/ c) * _)). apply mul_le_compat_pos; auto.
    apply mul_pos_pos; [rewrite <- Q0; apply archimedean.Qle; auto|apply abs_nonneg].
  - rewrite (mulC 1), mul1. apply (le_trans _ (inject_Q (/ c) * inject_Q r)).
    + apply mul_le_compat_pos; auto. rewrite <- Q0. apply archimedean.Qle. auto.
    + rewrite <- archimedean.Qmult. apply archimedean.Qle.
      assert (R0 : QArith_base.Qle 0 r).
      { apply (Qle_of (R := CRealConstructive)). apply (le_trans _ _ _ (abs_nonneg _) N). }
      apply Qmult_le_compat_r; auto.
Qed.

Lemma inv_in (y : BReal) : 1 <= toC y -> contains (inv_approx (toC y)) (invball y).
Proof.
  intros Y1 k. split; [simpl; lia|].
  pose proof (contains_toC y (k + 3)%nat) as [E N].
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat (k + 3)))) with (pw (k + 3)) in N.
  fold (ball_center (k + 3) (bs y (k + 3)%nat)) (ball_radius (k + 3) (bs y (k + 3)%nat)) in N.
  set (c := ball_center (k + 3) (bs y (k + 3)%nat)) in *. set (r := ball_radius (k + 3) (bs y (k + 3)%nat)) in *.
  assert (R : QArith_base.Qle r ((1 # pw k) * (1 # 2))).
  { apply (Qle_trans _ _ _ (radius_le y (k + 3))). unfold QArith_base.Qle, QArith_base.Qmult. cbn [Qnum Qden].
    rewrite !Pos2Z.inj_mul, pw_add. change (Zpos (pw 3)) with 8%Z. pose proof (Pos2Z.is_pos (pw k)). nia. }
  assert (P1 : QArith_base.Qle (1 # pw k) 1) by (unfold QArith_base.Qle; simpl; lia).
  assert (C : QArith_base.Qle (1 # 2) c).
  { assert (L : QArith_base.Qle 1 (c + r)).
    { apply (Qle_of (R := CRealConstructive)).
      rewrite archimedean.Qplus, Q1. apply (le_trans _ _ _ Y1).
      apply (le_plus_compat _ _ (inject_Q c)) in N.
      setoid_replace (toC y) with (toC y - inject_Q c + inject_Q c) at 1 by ring.
      apply (le_trans _ (abs (toC y - inject_Q c) + inject_Q c)); [apply le_plus_compat, CRle_abs|].
      rewrite (addC (inject_Q r)) in N. exact N. }
    lra. }
  pose proof (inv_near _ _ _ _ Y1 (inv_approx_spec _ Y1) (inv_approx_pos _ Y1) N C) as Ni.
  apply (near_weaken _ _ _ _ _ Ni).
  pose proof (of_Q_round (Z.of_nat k) (Nat2Z.is_nonneg k) (/ c)) as O.
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k) in *. cbn [m e invball of_Q]. fold c.
  assert (T : Qeq (2 # pw k) ((1 # pw k) + (1 # pw k))).
  { unfold Qeq, QArith_base.Qplus. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. lia. }
  rewrite T. lra.
Qed.

Lemma one_le_max x : 1 <= toC (cmax cone x).
Proof. rewrite toC_max, toC_one. apply max_left. Qed.

Definition cinv x : BReal :=
  mkB _ (inv_e (cmax cone x)) _ (inv_in (cmax cone x) (one_le_max x)).

Lemma toC_inv x : toC (cinv x) == inv_approx (toC (cmax cone x)).
Proof. apply toC_mkB. Qed.

Lemma max_of_le (u v : RQ) : u <= v -> (u + v + abs (v - u)) * inject_Q (1 # 2) == v.
Proof.
  intros H. rewrite abs_pos.
  - setoid_replace (u + v + (v - u)) with (v + v) by ring. apply half_twice.
  - apply (le_plus_compat _ _ (- u)) in H. setoid_replace (u + - u) with (0 : RQ) in H by ring. exact H.
Qed.
End Inv.

Arguments toC : simpl never.
Arguments czero : simpl never.
Arguments cone : simpl never.
Arguments cinject_Q : simpl never.
Arguments cadd : simpl never.
Arguments copp : simpl never.
Arguments cmul : simpl never.
Arguments cabs : simpl never.
Arguments cmax : simpl never.
Arguments cinv : simpl never.

Local Open Scope algebra_scope.

Add Ring RQRing5 : (ComRingTheory (A := RQ)).

(* the limit, computed on balls: ball k is the ball k + 3 of xn (k + 3), widened by 2^-(k+3) *)
Definition limball (xn : nat -> BReal) (k : nat) : ball :=
  let b := bs (xn (k + 3)%nat) (k + 3)%nat in round 3 (B (m b) (e b + 1)).

Lemma lim_e xn k : (0 <= e (limball xn k) <= 4)%Z.
Proof.
  unfold limball. pose proof (bs_e (xn (k + 3)%nat) (k + 3)%nat).
  apply round_e; simpl; change (Zpos (pw 3)) with 8%Z; lia.
Qed.

(* xn converges fast: the values toC (xn n) form a fast Cauchy sequence *)
Lemma lim_in xn (H : fast_cauchy_neighboring (fun n => toC (xn n))) :
  contains (proj1_sig (has_limit _ H)) (limball xn).
Proof.
  unfold limball. apply (contains_round 3 _ (fun k => B (m (bs (xn (k + 3)%nat) (k + 3)%nat)) (e (bs (xn (k + 3)%nat) (k + 3)%nat) + 1))).
  intros k. destruct (has_limit _ H) as [L HL]. simpl proj1_sig.
  specialize (HL (k + 3)%nat). rewrite inv2_npow_spec in HL.
  rewrite <- pw_Qpower in HL.
  destruct (contains_toC (xn (k + 3)%nat) (k + 3)%nat) as [E N]. split; [simpl; lia|].
  unfold near in *. change (Z.to_pos (Z.shiftl 1 (Z.of_nat (k + 3)%nat))) with (pw (k + 3)%nat) in *.
  set (v := toC (xn (k + 3)%nat)) in *. set (b := bs (xn (k + 3)%nat) (k + 3)%nat) in *. cbn [m e].
  setoid_replace (L - inject_Q (m b # pw (k + 3)%nat)) with ((L - v) + (v - inject_Q (m b # pw (k + 3)%nat))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ HL N)).
  rewrite <- archimedean.Qplus. apply archimedean.Qle.
  unfold QArith_base.Qle, QArith_base.Qplus. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. nia.
Qed.

Definition climit xn (H : fast_cauchy_neighboring (fun n => toC (xn n))) : BReal := mkB _ (lim_e xn) _ (lim_in xn H).
