(* Real numbers as sequences of balls, and their instance of ConstructiveReals. *)
From Stdlib Require Import Qpower Qround Qminmax ZArith QArith Qabs Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals ConstructiveCauchyAbs ConstructiveEpsilon ConstructiveCauchyReals ConstructiveRcomplete ConstructiveAbs.
Require Import algebra archimedean ball.

(* The Cauchy reals of the standard library as reals of the development.
   The instances for any R : ConstructiveReals are in archimedean.v; completeness
   (has_limit) is derived there from CR_complete. *)
Definition q (x : Z) (y : positive) := ({| Qnum := x; Qden := y |}).
Notation RQ := (CRcarrier CRealConstructive).

Lemma two_pow_Qpower n : Qeq (2 ^ Z.of_nat n) (Z.pos (two_pow n) # 1).
Proof.
  induction n; [reflexivity|].
  rewrite Nat2Z.inj_succ, <- Z.add_1_r, Qpower_plus by (intro E; discriminate E).
  rewrite IHn. cbn [two_pow]. unfold Qeq; simpl. rewrite Pos2Z.inj_mul. lia.
Qed.

Lemma inv2_npow_spec n : npow (inv2 : RQ) n == archimedean.inject_Q (2 ^ (- Z.of_nat n)).
Proof.
  rewrite npow_inv2. apply injectQ_proper. rewrite Qpower_opp, two_pow_Qpower. reflexivity.
Qed.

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

(* BReal as an instance of ConstructiveReals of the standard library.

   x < y is the type of levels k at which ball k of x lies below ball k of y (gap).
   Every function that returns such a level computes it from balls and rationals
   (gap_by, pw_level); only find_gap, the field CRltEpsilon, searches k = 0, 1, 2, ...
   (ConstructiveEpsilon).  The laws, which are propositions, are proved through the
   values toC x : CReal, since x < y has a level exactly if toC x < toC y
   (gap_sound, gap_complete). *)

Definition ball_upper (x : BReal) k : Q := (ball_center k (bs x k) + ball_radius k (bs x k))%Q.
Definition ball_lower (x : BReal) k : Q := (ball_center k (bs x k) - ball_radius k (bs x k))%Q.

(* ball k of x lies below ball k of y *)
Definition gap (x y : BReal) (k : nat) : Prop := QArith_base.Qlt (ball_upper x k) (ball_lower y k).

Definition gap_dec x y k : {gap x y k} + {~ gap x y k} :=
  match Qlt_le_dec (ball_upper x k) (ball_lower y k) with
  | left H => left H
  | right H => right (Qle_not_lt _ _ H)
  end.

Definition blt (x y : BReal) : Set := { k : nat | gap x y k }.

(* the first level with a gap *)
Definition find_gap x y (H : exists k, gap x y k) : blt x y :=
  constructive_indefinite_ground_description_nat _ (gap_dec x y) H.

Section Values.
Local Open Scope algebra_scope.
Add Ring RQRing : (ComRingTheory (A := RQ)).

Lemma toC_upper x k : toC x <= inject_Q (ball_upper x k).
Proof.
  destruct (contains_toC x k) as [_ N]. unfold near in N.
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k) in N.
  fold (ball_center k (bs x k)) (ball_radius k (bs x k)) in N.
  destruct (proj2 (CRabs_def _ _ _) N) as [N1' _].
  assert (N1 : toC x - inject_Q (ball_center k (bs x k)) <= inject_Q (ball_radius k (bs x k))) by exact N1'.
  unfold ball_upper. rewrite archimedean.Qplus. apply (le_plus_compat _ _ (inject_Q (ball_center k (bs x k)))) in N1.
  setoid_replace (toC x - inject_Q (ball_center k (bs x k)) + inject_Q (ball_center k (bs x k))) with (toC x) in N1 by ring.
  rewrite addC. exact N1.
Qed.

Lemma toC_lower x k : inject_Q (ball_lower x k) <= toC x.
Proof.
  destruct (contains_toC x k) as [_ N]. unfold near in N.
  change (Z.to_pos (Z.shiftl 1 (Z.of_nat k))) with (pw k) in N.
  fold (ball_center k (bs x k)) (ball_radius k (bs x k)) in N.
  destruct (proj2 (CRabs_def _ _ _) N) as [_ N2'].
  assert (N2 : - (toC x - inject_Q (ball_center k (bs x k))) <= inject_Q (ball_radius k (bs x k))) by exact N2'.
  unfold ball_lower, Qminus. rewrite archimedean.Qplus, Qneg.
  apply (le_plus_compat _ _ (toC x - inject_Q (ball_radius k (bs x k)))) in N2.
  setoid_replace (- (toC x - inject_Q (ball_center k (bs x k))) + (toC x - inject_Q (ball_radius k (bs x k))))
    with ((inject_Q (ball_center k (bs x k)) : RQ) + - inject_Q (ball_radius k (bs x k))) in N2 by ring.
  setoid_replace (inject_Q (ball_radius k (bs x k)) + (toC x - inject_Q (ball_radius k (bs x k)))) with (toC x) in N2 by ring.
  exact N2.
Qed.

Lemma le_eq (a b : RQ) : a == b -> a <= b.
Proof. intros E. rewrite E. apply le_refl. Qed.

Lemma ge_eq (a b : RQ) : a == b -> b <= a.
Proof. intros E. rewrite E. apply le_refl. Qed.
End Values.

Lemma gap_sound x y k : gap x y k -> CRlt _ (toC x) (toC y).
Proof.
  intros G. apply (CRle_lt_trans _ _ _ (toC_upper x k)).
  apply (CRlt_le_trans _ _ _ (CR_of_Q_lt _ _ _ G)). apply toC_lower.
Qed.

Definition blt_sound x y (H : blt x y) : CRlt _ (toC x) (toC y) := gap_sound x y (proj1_sig H) (proj2_sig H).

Lemma radius_quarter x k : QArith_base.Qle (ball_radius k (bs x k)) (4 * (1 # pw k)).
Proof.
  eapply Qle_trans; [apply radius_le|]. unfold QArith_base.Qle, QArith_base.Qmult. simpl. lia.
Qed.

Lemma Q_le_of q r (z : RQ) : CRle _ (CR_of_Q _ q) z -> CRle _ z (CR_of_Q _ r) -> QArith_base.Qle q r.
Proof.
  intros A B. apply Qnot_lt_le. intros L. apply B. exact (CRlt_le_trans _ _ _ (CR_of_Q_lt _ _ _ L) A).
Qed.

Lemma lower_upper x k l : QArith_base.Qle (ball_lower x k) (ball_upper x l).
Proof. exact (Q_le_of _ _ _ (toC_lower x k) (toC_upper x l)). Qed.

Lemma width_le x k : QArith_base.Qle (ball_upper x k - ball_lower x k) (8 * (1 # pw k)).
Proof. pose proof (radius_quarter x k). unfold ball_upper, ball_lower. lra. Qed.

(* bounds a of x and b of y that are far enough apart give a gap at level k *)
Lemma gap_of x y (a b : Q) k : CRle _ (toC x) (CR_of_Q _ a) -> CRle _ (CR_of_Q _ b) (toC y) ->
  QArith_base.Qlt a b -> QArith_base.Qle (1 # pw k) ((b - a) * (1 # 32)) -> gap x y k.
Proof.
  intros A B L K. pose proof (Q_le_of _ _ _ (toC_lower x k) A). pose proof (Q_le_of _ _ _ B (toC_upper y k)).
  pose proof (width_le x k). pose proof (width_le y k). unfold gap. lra.
Qed.

Lemma pos32 a b : QArith_base.Qlt a b -> QArith_base.Qlt 0 ((b - a) * (1 # 32)).
Proof. intros. lra. Qed.

(* the level of the gap given by rational bounds a < b, computed from a and b *)
Definition gap_by x y (a b : Q) (A : CRle _ (toC x) (CR_of_Q _ a)) (B : CRle _ (CR_of_Q _ b) (toC y))
  (L : QArith_base.Qlt a b) : blt x y :=
  exist _ (pw_level ((b - a) * (1 # 32))) (gap_of x y a b _ A B L (pw_level_spec _ (pos32 a b L))).

Lemma gap_complete x y : CRlt _ (toC x) (toC y) -> exists k, gap x y k.
Proof.
  intros H. destruct (CR_Q_dense _ _ _ H) as [q [X1 Y1]].
  destruct (CR_Q_dense _ _ _ X1) as [q0 [X0 Q0]]. destruct (CR_Q_dense _ _ _ Y1) as [q3 [Q3 Y3]].
  apply lt_CR_of_Q in Q0. apply lt_CR_of_Q in Q3.
  exists (pw_level ((q3 - q0) * (1 # 32))).
  apply (gap_of x y q0 q3); [apply CRlt_asym, X0|apply CRlt_asym, Y3|lra|apply pw_level_spec; lra].
Qed.

(* the order and equality of the ConstructiveReals record *)
Definition ble (x y : BReal) : Prop := blt y x -> False.
Definition beq (x y : BReal) : Prop := ble y x /\ ble x y.

Lemma ble_toC x y : ble x y <-> CRle _ (toC x) (toC y).
Proof.
  split; intros H L.
  - destruct (gap_complete _ _ L) as [k G]. exact (H (exist _ k G)).
  - exact (H (blt_sound _ _ L)).
Qed.

Lemma ble_of x y : toC x <= toC y -> ble x y.
Proof. intros H. apply (proj2 (ble_toC x y)). exact H. Qed.

Lemma beq_toC x y : beq x y <-> toC x == toC y.
Proof.
  rewrite req_iff. split; intros [A B]; split; apply ble_toC || (apply (proj2 (ble_toC _ _))); auto.
Qed.

Lemma CRlt_eq (a a' b b' : RQ) : a == a' -> b == b' -> CRlt _ a b -> CRlt _ a' b'.
Proof.
  intros A B H. apply req_iff in A, B. destruct A as [A1 A2], B as [B1 B2]. exact (CRle_lt_trans _ _ _ A1 (CRlt_le_trans _ _ _ H B2)).
Qed.

Lemma lt_to x y (a b : RQ) : toC x == a -> toC y == b -> blt x y -> CRlt _ a b.
Proof. intros Ea Eb H. exact (CRlt_eq _ _ _ _ Ea Eb (blt_sound _ _ H)). Qed.

Lemma trans_bound x y z k l : gap x y k -> gap y z l -> QArith_base.Qlt (ball_upper x k) (ball_lower z l).
Proof. intros G1 G2. pose proof (lower_upper y k l). unfold gap in *. lra. Qed.

Definition blt_trans x y z (H1 : blt x y) (H2 : blt y z) : blt x z :=
  gap_by x z _ _ (toC_upper x (proj1_sig H1)) (toC_lower z (proj1_sig H2))
    (trans_bound x y z _ _ (proj2_sig H1) (proj2_sig H2)).

Lemma blt_asym x y : blt x y -> blt y x -> False.
Proof. intros H1 H2. exact (CRlt_asym _ _ (blt_sound _ _ H1) (blt_sound _ _ H2)). Qed.

(* a level at which balls are narrower than half the gap between x and y at level k *)
Definition gap_level x y k : nat := pw_level ((ball_lower y k - ball_upper x k) * (1 # 16)).

Lemma gap_level_width x y z k : gap x y k ->
  QArith_base.Qle (ball_upper z (gap_level x y k) - ball_lower z (gap_level x y k))
                  ((ball_lower y k - ball_upper x k) * (1 # 2)).
Proof.
  intros G. unfold gap in G. pose proof (width_le z (gap_level x y k)).
  pose proof (pw_level_spec ((ball_lower y k - ball_upper x k) * (1 # 16))). unfold gap_level in *. lra.
Qed.

Lemma cotrans_left x y z k : gap x z k ->
  QArith_base.Qlt ((ball_upper x k + ball_lower z k) * (1 # 2)) (ball_center (gap_level x z k) (bs y (gap_level x z k))) ->
  QArith_base.Qlt (ball_upper x k) (ball_lower y (gap_level x z k)).
Proof.
  intros G C. pose proof (gap_level_width x z y k G). unfold gap, ball_upper, ball_lower in *. lra.
Qed.

Lemma cotrans_right x y z k : gap x z k ->
  QArith_base.Qle (ball_center (gap_level x z k) (bs y (gap_level x z k))) ((ball_upper x k + ball_lower z k) * (1 # 2)) ->
  QArith_base.Qlt (ball_upper y (gap_level x z k)) (ball_lower z k).
Proof.
  intros G C. pose proof (gap_level_width x z y k G). unfold gap, ball_upper, ball_lower in *. lra.
Qed.

(* cotransitivity on balls: compare the center of a ball of y, narrower than half the
   gap between x and z, with the middle of the gap *)
Definition blt_cotrans x y z (H : blt x z) : blt x y + blt y z :=
  let k := proj1_sig H in let K := gap_level x z k in
  match Qlt_le_dec ((ball_upper x k + ball_lower z k) * (1 # 2)) (ball_center K (bs y K)) with
  | left C => inl (gap_by x y _ _ (toC_upper x k) (toC_lower y K) (cotrans_left x y z k (proj2_sig H) C))
  | right C => inr (gap_by y z _ _ (toC_upper y K) (toC_lower z k) (cotrans_right x y z k (proj2_sig H) C))
  end.

Definition bltProp x y : Prop := exists k, gap x y k.

Definition blt_forget x y (H : blt x y) : bltProp x y := ex_intro _ (proj1_sig H) (proj2_sig H).

(* search for a level with a gap for one of the two pairs *)
Definition blt_disjunct a b c d (H : bltProp a b \/ bltProp c d) : blt a b + blt c d.
Proof.
  assert (E : exists k, gap a b k \/ gap c d k) by (destruct H as [[k G]|[k G]]; exists k; auto).
  assert (Dec : forall k, {gap a b k \/ gap c d k} + {~ (gap a b k \/ gap c d k)}).
  { intros k. destruct (gap_dec a b k), (gap_dec c d k); tauto. }
  destruct (constructive_indefinite_ground_description_nat _ Dec E) as [k Gk].
  destruct (gap_dec a b k) as [G|G]; [left; exact (exist _ k G)|right; exists k; tauto].
Defined.

Section Q.
Local Open Scope algebra_scope.

Definition bQ_lt q r (H : QArith_base.Qlt q r) : blt (cinject_Q q) (cinject_Q r) :=
  gap_by _ _ q r (le_eq _ _ (toC_inject_Q q)) (ge_eq _ _ (toC_inject_Q r)) H.

Lemma bQ_lt_reflect q r : blt (cinject_Q q) (cinject_Q r) -> QArith_base.Qlt q r.
Proof. intros H. apply (lt_CR_of_Q CRealConstructive). exact (lt_to _ _ _ _ (toC_inject_Q q) (toC_inject_Q r) H). Qed.
End Q.

Section Ring.
Local Open Scope algebra_scope.
Add Ring RQRing2 : (ComRingTheory (A := RQ)).

Ltac to_values := repeat (apply (proj2 (beq_toC _ _)) || apply (proj2 (ble_toC _ _)));
  repeat (rewrite toC_zero || rewrite toC_one || rewrite toC_inject_Q || rewrite toC_add
    || rewrite toC_opp || rewrite toC_mul || rewrite toC_abs).

Lemma inject_Q0 : inject_Q 0%Q == (0 : RQ). Proof. apply Q0. Qed.
Lemma inject_Q1 : inject_Q 1%Q == (1 : RQ). Proof. apply Q1. Qed.

Lemma bQ_plus q r : beq (cinject_Q (q + r)) (cadd (cinject_Q q) (cinject_Q r)).
Proof. to_values. apply archimedean.Qplus. Qed.

Lemma bQ_mult q r : beq (cinject_Q (q * r)) (cmul (cinject_Q q) (cinject_Q r)).
Proof. to_values. apply archimedean.Qmult. Qed.

Lemma bring : ring_theory (cinject_Q 0) (cinject_Q 1) cadd cmul (fun x y => cadd x (copp y)) copp beq.
Proof. constructor; intros; to_values; rewrite ?inject_Q0, ?inject_Q1; ring. Qed.

Lemma bring_ext : ring_eq_ext cadd cmul copp beq.
Proof.
  constructor.
  - intros a b E c d F. apply beq_toC in E, F. to_values. rewrite E, F. reflexivity.
  - intros a b E c d F. apply beq_toC in E, F. to_values. rewrite E, F. reflexivity.
  - intros a b E. apply beq_toC in E. to_values. rewrite E. reflexivity.
Qed.

Definition bzero_lt_one : blt (cinject_Q 0) (cinject_Q 1) := bQ_lt 0 1 ltac:(reflexivity).

(* r + r1 < r + r2 from bounds of r narrower than the gap between r1 and r2 *)
Lemma plus_upper r s j k : toC (cadd r s) <= inject_Q (ball_upper r j + ball_upper s k).
Proof. rewrite toC_add, archimedean.Qplus. apply le_le_plus_le; apply toC_upper. Qed.

Lemma plus_lower r s j k : inject_Q (ball_lower r j + ball_lower s k) <= toC (cadd r s).
Proof. rewrite toC_add, archimedean.Qplus. apply le_le_plus_le; apply toC_lower. Qed.

Lemma plus_bound r r1 r2 k : gap r1 r2 k ->
  QArith_base.Qlt (ball_upper r (gap_level r1 r2 k) + ball_upper r1 k)
                  (ball_lower r (gap_level r1 r2 k) + ball_lower r2 k).
Proof. intros G. pose proof (gap_level_width r1 r2 r k G). unfold gap in G. lra. Qed.

Definition bplus_lt_compat_l r r1 r2 (H : blt r1 r2) : blt (cadd r r1) (cadd r r2) :=
  let k := proj1_sig H in let j := gap_level r1 r2 k in
  gap_by _ _ _ _ (plus_upper r r1 j k) (plus_lower r r2 j k) (plus_bound r r1 r2 k (proj2_sig H)).

Lemma reg_upper r s j k : toC s <= inject_Q (ball_upper (cadd r s) k - ball_lower r j).
Proof.
  setoid_replace (toC s) with (toC (cadd r s) + - toC r) by (rewrite toC_add; ring).
  unfold Qminus. rewrite archimedean.Qplus, Qneg. apply le_le_plus_le; [apply toC_upper|].
  apply opp_pos. setoid_replace (- - toC r) with (toC r) by ring.
  setoid_replace (- - (inject_Q (ball_lower r j) : RQ)) with (inject_Q (ball_lower r j) : RQ) by ring. apply toC_lower.
Qed.

Lemma reg_lower r s j k : inject_Q (ball_lower (cadd r s) k - ball_upper r j) <= toC s.
Proof.
  setoid_replace (toC s) with (toC (cadd r s) + - toC r) by (rewrite toC_add; ring).
  unfold Qminus. rewrite archimedean.Qplus, Qneg. apply le_le_plus_le; [apply toC_lower|].
  apply opp_pos. setoid_replace (- - toC r) with (toC r) by ring.
  setoid_replace (- - (inject_Q (ball_upper r j) : RQ)) with (inject_Q (ball_upper r j) : RQ) by ring. apply toC_upper.
Qed.

Lemma reg_bound r r1 r2 k : gap (cadd r r1) (cadd r r2) k ->
  QArith_base.Qlt (ball_upper (cadd r r1) k - ball_lower r (gap_level (cadd r r1) (cadd r r2) k))
                  (ball_lower (cadd r r2) k - ball_upper r (gap_level (cadd r r1) (cadd r r2) k)).
Proof. intros G. pose proof (gap_level_width _ _ r k G). unfold gap in G. lra. Qed.

Definition bplus_lt_reg_l r r1 r2 (H : blt (cadd r r1) (cadd r r2)) : blt r1 r2 :=
  let k := proj1_sig H in let j := gap_level (cadd r r1) (cadd r r2) k in
  gap_by _ _ _ _ (reg_upper r r1 j k) (reg_lower r r2 j k) (reg_bound r r1 r2 k (proj2_sig H)).

Lemma zero_ball k : bs (cinject_Q 0) k = B 0 1.
Proof. reflexivity. Qed.

Lemma lower_pos x k : gap (cinject_Q 0) x k -> QArith_base.Qlt 0 (ball_lower x k).
Proof.
  unfold gap, ball_upper. rewrite zero_ball.
  change (ball_center k (B 0 1)) with (0 # pw k). change (ball_radius k (B 0 1)) with (1 # pw k).
  assert (Z0 : Qeq (0 # pw k) 0) by reflexivity.
  assert (QArith_base.Qle 0 (1 # pw k)) by (unfold QArith_base.Qle; simpl; lia). lra.
Qed.

Lemma mul_lower x y k l : gap (cinject_Q 0) x k -> gap (cinject_Q 0) y l ->
  inject_Q (ball_lower x k * ball_lower y l) <= toC (cmul x y).
Proof.
  intros Gx Gy. pose proof (lower_pos x k Gx). pose proof (lower_pos y l Gy).
  rewrite toC_mul, archimedean.Qmult.
  apply mul_le_le_compat_pos; try (rewrite <- Q0; apply archimedean.Qle; lra); apply toC_lower.
Qed.

Lemma mul_bound x y k l : gap (cinject_Q 0) x k -> gap (cinject_Q 0) y l ->
  QArith_base.Qlt 0 (ball_lower x k * ball_lower y l).
Proof. intros Gx Gy. apply Qmult_lt_0_compat; apply lower_pos; assumption. Qed.

Definition bmult_lt_0_compat x y (Hx : blt (cinject_Q 0) x) (Hy : blt (cinject_Q 0) y) :
  blt (cinject_Q 0) (cmul x y) :=
  gap_by _ _ _ _ (le_eq _ _ (toC_inject_Q 0)) (mul_lower x y _ _ (proj2_sig Hx) (proj2_sig Hy))
    (mul_bound x y _ _ (proj2_sig Hx) (proj2_sig Hy)).

Lemma mid_left u l : QArith_base.Qlt u l -> QArith_base.Qlt u ((u + l) * (1 # 2)).
Proof. intros. lra. Qed.

Lemma mid_right u l : QArith_base.Qlt u l -> QArith_base.Qlt ((u + l) * (1 # 2)) l.
Proof. intros. lra. Qed.

(* a rational between x and y: the middle of the gap *)
Definition bQ_dense x y (H : blt x y) :
  { q : Q & prod (blt x (cinject_Q q)) (blt (cinject_Q q) y) } :=
  let k := proj1_sig H in let q := ((ball_upper x k + ball_lower y k) * (1 # 2))%Q in
  existT _ q
    (gap_by _ _ _ _ (toC_upper x k) (ge_eq _ _ (toC_inject_Q q)) (mid_left _ _ (proj2_sig H)),
     gap_by _ _ _ _ (le_eq _ _ (toC_inject_Q q)) (toC_lower y k) (mid_right _ _ (proj2_sig H))).

(* x is below |m0| + e0 + 1 *)
Definition arch_bound (x : BReal) : positive := Z.to_pos (Z.abs (m (bs x 0)) + e (bs x 0) + 1).

Lemma arch_bound_spec x : QArith_base.Qlt (ball_upper x 0) (Z.pos (arch_bound x) # 1).
Proof.
  pose proof (bs_e x 0). unfold ball_upper, ball_center, ball_radius, arch_bound. change (pw 0) with 1%positive.
  unfold QArith_base.Qlt, QArith_base.Qplus. simpl. rewrite Pos.mul_1_r, Z2Pos.id by lia. lia.
Qed.

Definition barchimedean x : { n : positive & blt x (cinject_Q (Z.pos n # 1)) } :=
  existT _ (arch_bound x)
    (gap_by _ _ _ _ (toC_upper x 0) (ge_eq _ _ (toC_inject_Q _)) (arch_bound_spec x)).

Lemma babs_def x y : (ble x y /\ ble (copp x) y) <-> ble (cabs x) y.
Proof.
  rewrite !ble_toC, toC_opp, toC_abs. apply (CRabs_def _ (toC x) (toC y)).
Qed.
End Ring.

Section Inv.
Local Open Scope algebra_scope.
Add Ring RQRing3 : (ComRingTheory (A := RQ)).

Definition br_two_pow (k : nat) : BReal := cinject_Q (Z.pos (pw k) # 1).

(* 1/x for x >= 2^-k, through the inverse of max 1 y for y = 2^k x >= 1 *)
Definition pos_inv (k : nat) (x : BReal) : BReal := cmul (br_two_pow k) (cinv (cmul (br_two_pow k) x)).

Lemma gap_zero_pos x k : gap (cinject_Q 0) x k -> 1 <= toC (cmul (br_two_pow k) x).
Proof.
  intros G. unfold gap, ball_upper, ball_lower in G. rewrite zero_ball in G.
  change (ball_center k (B 0 1)) with (0 # pw k) in G. change (ball_radius k (B 0 1)) with (1 # pw k) in G.
  rewrite toC_mul. unfold br_two_pow. rewrite toC_inject_Q.
  apply (le_trans _ (inject_Q (Z.pos (pw k) # 1) * inject_Q (1 # pw k))).
  - rewrite <- archimedean.Qmult, <- Q1. apply archimedean.Qle. unfold QArith_base.Qle, QArith_base.Qmult. simpl. lia.
  - apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle; unfold QArith_base.Qle; simpl; lia|].
    refine (le_trans _ _ _ _ (toC_lower x k)). apply archimedean.Qle.
    unfold ball_lower. assert (Z0 : Qeq (0 # pw k) 0) by reflexivity. lra.
Qed.

Lemma pos_inv_spec k x : gap (cinject_Q 0) x k -> toC (pos_inv k x) * toC x == 1.
Proof.
  intros G. pose proof (gap_zero_pos x k G) as Y1. unfold pos_inv.
  rewrite toC_mul, toC_inv.
  assert (M : toC (cmax cone (cmul (br_two_pow k) x)) == toC (cmul (br_two_pow k) x)).
  { rewrite toC_max, toC_one. apply max_of_le. exact Y1. }
  pose proof (inv_approx_spec _ (one_le_max (cmul (br_two_pow k) x))) as S.
  setoid_replace (toC (br_two_pow k) * inv_approx (toC (cmax cone (cmul (br_two_pow k) x))) * toC x)
    with ((toC (br_two_pow k) * toC x) * inv_approx (toC (cmax cone (cmul (br_two_pow k) x)))) by ring.
  rewrite <- toC_mul, <- M. exact S.
Qed.

Lemma gap_zero_opp x k : gap x (cinject_Q 0) k -> gap (cinject_Q 0) (copp x) k.
Proof.
  unfold gap, ball_upper, ball_lower. rewrite !zero_ball. change (bs (copp x) k) with (bneg (bs x k)).
  unfold ball_center, ball_radius. cbn [m e bneg].
  unfold QArith_base.Qlt, QArith_base.Qplus, Qminus, QArith_base.Qopp. simpl. nia.
Qed.

Definition binv (x : BReal) (H : blt x (cinject_Q 0) + blt (cinject_Q 0) x) : BReal :=
  match H with
  | inl (exist _ k _) => copp (pos_inv k (copp x))
  | inr (exist _ k _) => pos_inv k x
  end.

Lemma binv_spec x H : toC (binv x H) * toC x == 1.
Proof.
  destruct H as [[k G]|[k G]]; cbn [binv].
  - pose proof (pos_inv_spec k (copp x) (gap_zero_opp x k G)) as S. rewrite toC_opp in *.
    setoid_replace (- toC (pos_inv k (copp x)) * toC x) with (toC (pos_inv k (copp x)) * - toC x) by ring.
    exact S.
  - exact (pos_inv_spec k x G).
Qed.

Lemma binv_l x H : beq (cmul (binv x H) x) (cinject_Q 1).
Proof. apply beq_toC. rewrite toC_mul, toC_inject_Q, inject_Q1. apply binv_spec. Qed.

Lemma inv_bound x k : gap (cinject_Q 0) x k -> QArith_base.Qlt 0 (/ ball_upper x k).
Proof. intros G. apply Qinv_lt_0_compat. pose proof (lower_pos x k G). pose proof (lower_upper x k k). lra. Qed.

(* 1/x is above 1/u for an upper bound u of x *)
Lemma inv_lower x H k : gap (cinject_Q 0) x k -> inject_Q (/ ball_upper x k) <= toC (binv x H).
Proof.
  intros G. pose proof (lower_pos x k G). pose proof (lower_upper x k k).
  assert (T : CRlt _ (CR_of_Q _ 0) (toC x)) by exact (CRlt_eq _ _ _ _ (toC_inject_Q 0) (reflexivity _) (gap_sound _ _ _ G)).
  assert (U : inject_Q (/ ball_upper x k) * toC x <= 1).
  { apply (le_trans _ (inject_Q (/ ball_upper x k) * inject_Q (ball_upper x k))).
    - apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle, Qlt_le_weak, (inv_bound x k G)|apply toC_upper].
    - apply le_eq, injectQ_inv. intros Z. lra. }
  change (CRle _ (inject_Q (/ ball_upper x k)) (toC (binv x H))). intros L.
  exact (U (CRlt_eq _ _ _ _ (binv_spec x H) (reflexivity _) (CRmult_lt_compat_r _ _ _ T L))).
Qed.

Definition binv_0_lt_compat x H (P : blt (cinject_Q 0) x) : blt (cinject_Q 0) (binv x H) :=
  gap_by _ _ _ _ (le_eq _ _ (toC_inject_Q 0)) (inv_lower x H _ (proj2_sig P)) (inv_bound x _ (proj2_sig P)).
End Inv.

Section Complete.
Local Open Scope algebra_scope.
Add Ring RQRing4 : (ComRingTheory (A := RQ)).

Definition bcauchy (xn : nat -> BReal) : Set :=
  forall p : positive, { n : nat | forall i j, (n <= i)%nat -> (n <= j)%nat ->
    ble (cabs (cadd (xn i) (copp (xn j)))) (cinject_Q (1 # p)) }.

Definition bcv (xn : nat -> BReal) (l : BReal) : Set :=
  forall p : positive, { n : nat | forall i, (n <= i)%nat ->
    ble (cabs (cadd (xn i) (copp l))) (cinject_Q (1 # p)) }.

Lemma inv2_pow k : npow (inv2 : RQ) k == inject_Q (1 # pw k).
Proof. rewrite inv2_npow_spec, pw_Qpower. reflexivity. Qed.

Lemma climit_spec s H n : abs (toC (climit s H) - toC (s n)) <= inject_Q (1 # pw n).
Proof.
  unfold climit. rewrite toC_mkB, <- inv2_pow. exact (proj2_sig (has_limit _ H) n).
Qed.

Section Sub.
Variables (xn : nat -> BReal) (C : bcauchy xn).
Let N p := proj1_sig (C p).

(* indices of a fast subsequence: idx k >= N 2^(k+1), increasing *)
Fixpoint idx (k : nat) : nat :=
  match k with O => N (pw 1) | S k => Nat.max (idx k) (N (pw (S (S k)))) end.

Lemma idx_ge k : (N (pw (S k)) <= idx k)%nat.
Proof. destruct k; simpl; lia. Qed.

Lemma idx_mono k l : (k <= l)%nat -> (idx k <= idx l)%nat.
Proof. induction 1; simpl; lia. Qed.

Lemma cauchy_values i j k : (N (pw k) <= i)%nat -> (N (pw k) <= j)%nat ->
  abs (toC (xn i) - toC (xn j)) <= inject_Q (1 # pw k).
Proof.
  intros I J. pose proof (proj2_sig (C (pw k)) i j I J) as B. apply ble_toC in B.
  rewrite toC_abs, toC_add, toC_opp, toC_inject_Q in B. exact B.
Qed.

Lemma sub_fast : fast_cauchy_neighboring (fun k => toC (xn (idx k))).
Proof.
  intros k. rewrite inv2_pow.
  apply cauchy_values; [apply (Nat.le_trans _ _ _ (idx_ge k)), idx_mono; lia|apply idx_ge].
Qed.

Definition blimit : BReal := climit (fun k => xn (idx k)) sub_fast.

Definition blimit_cv : bcv xn blimit.
Proof.
  intros p. destruct (small_pw ((1 # p) * (1 # 2))%Q) as [k Hk]; [reflexivity|].
  exists (idx k). intros i I. apply ble_of. rewrite toC_abs, toC_add, toC_opp, toC_inject_Q.
  setoid_replace (toC (xn i) - toC blimit) with ((toC (xn i) - toC (xn (idx k))) + - (toC blimit - toC (xn (idx k)))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp.
  apply (le_trans _ (inject_Q (1 # pw (S k)) + inject_Q (1 # pw k))).
  - apply le_le_plus_le; [|exact (climit_spec (fun k => xn (idx k)) sub_fast k)].
    pose proof (idx_ge k). apply cauchy_values; lia.
  - rewrite <- archimedean.Qplus. apply archimedean.Qle.
    assert (E : Qeq (1 # pw (S k)) ((1 # pw k) * (1 # 2))).
    { replace (S k) with (k + 1)%nat by lia. apply half_pw. }
    assert (QArith_base.Qle 0 (1 # p)) by (unfold QArith_base.Qle; simpl; lia). rewrite E. lra.
Defined.
End Sub.

Definition bcomplete xn (C : bcauchy xn) : { l : BReal & bcv xn l } :=
  existT _ (blimit xn C) (blimit_cv xn C).
End Complete.

Definition BRealConstructive : ConstructiveReals :=
  Build_ConstructiveReals BReal blt (blt_asym, blt_trans, blt_cotrans)
    bltProp find_gap blt_forget blt_disjunct
    cinject_Q bQ_lt bQ_lt_reflect
    cadd copp cmul bQ_plus bQ_mult bring bring_ext
    bzero_lt_one bplus_lt_compat_l bplus_lt_reg_l bmult_lt_0_compat
    binv binv_l binv_0_lt_compat
    bQ_dense barchimedean
    cabs babs_def
    bcomplete.

(* the ball reals as a field of the framework *)
Notation BR := (CRcarrier BRealConstructive).

Lemma toC_absR (x : BR) : toC (abs x) == abs (toC x).
Proof. apply toC_abs. Qed.
Lemma toC_minusR (x y : BR) : toC (x - y) == toC x - toC y.
Proof. change (toC (cadd x (copp y)) == toC x - toC y). rewrite toC_add, toC_opp. reflexivity. Qed.
Lemma toC_inject_QR q : toC (inject_Q q : BR) == inject_Q q.
Proof. apply toC_inject_Q. Qed.

(* a ball real lies in a ball exactly if its value toC does *)
Lemma inb_toC w (x : BR) b : @inb BRealConstructive w x b <-> @inb CRealConstructive w (toC x) b.
Proof.
  unfold inb, near. split; intros [E N]; split; auto.
  - apply ble_toC in N. rewrite toC_absR, toC_minusR, !toC_inject_QR in N. exact N.
  - apply ble_toC. rewrite toC_absR, toC_minusR, !toC_inject_QR. exact N.
Qed.
