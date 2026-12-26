(*
   Real numbers as sequences of balls

   Ball k of a real number has precision k and radius at most 4 * 2^-k, and any two of
   its balls overlap. The operations compute balls from balls. Their laws follow from
   those of the Cauchy reals of the standard library, through the value toC.

   Definitions:
     BReal == real numbers as sequences of balls bs, bounded by 2^bexp
     contains v f == the real number v lies in every ball of f
     toC x == the value of x as a Cauchy real, the limit of the centers
     mkB f b == the BReal with the balls f and the bound 2^b
     cadd, copp, cmul, cabs, cmax, cinv, climit == the operations on balls; cinv x is 1
         / max(1, x)
     gap x y k == ball k of x lies below ball k of y
     blt x y == x < y, a level k with a gap
     binv x == 1 / x for x apart from 0
     BRealConstructive == BReal as an instance of ConstructiveReals

   Main results:
     contains_eq : a real number that lies in every ball of x is the value of x
     gap_sound, gap_complete : x < y has a level with a gap if and only if toC x < toC y
     bcomplete : completeness, with the limit computed on balls
*)
From Stdlib Require Import Nnat Qpower Qround Qminmax ZArith QArith Qabs Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals ConstructiveCauchyAbs ConstructiveEpsilon ConstructiveCauchyReals ConstructiveRcomplete ConstructiveAbs.
Require Import algebra archimedean ball.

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

(** * Real numbers as sequences of balls *)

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

Definition pw (k : N) : positive := Z.to_pos (Z.shiftl 1 (Z.of_N k)).

Lemma pw_spec k : Zpos (pw k) = (2 ^ Z.of_N k)%Z.
Proof.
  unfold pw. rewrite Z.shiftl_1_l. apply Z2Pos.id. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma pw_add k j : Zpos (pw (k + j)) = (Zpos (pw k) * Zpos (pw j))%Z.
Proof. rewrite !pw_spec, N2Z.inj_add. apply Z.pow_add_r; lia. Qed.

Lemma pw_mono k j : (k <= j)%N -> (Zpos (pw k) <= Zpos (pw j))%Z.
Proof. intros H. rewrite !pw_spec. apply Z.pow_le_mono_r; lia. Qed.

Lemma pw_Qpower k : Qeq (Qmake 1 (pw k)) (2 ^ (- Z.of_N k)).
Proof.
  change (2 : Q) with (QArith_base.inject_Z 2).
  rewrite Qpower_opp, <- Zpower_Qpower by lia. rewrite <- pw_spec. reflexivity.
Qed.

Definition ball_center k (b : ball) : Q := Qmake (m b) (pw k).
Definition ball_radius k (b : ball) : Q := Qmake (e b) (pw k).

Record BReal := mkBReal {
  bs : N -> ball;
  bexp : N;
  bs_e : forall k, (0 <= e (bs k) <= 4)%Z;
  bs_exp : forall k, (Z.abs (m (bs k)) <= Zpos (pw bexp) * Zpos (pw k))%Z;
  bs_overlap : forall k l,
    QArith_base.Qle (Qabs (ball_center k (bs k) - ball_center l (bs l))) (ball_radius k (bs k) + ball_radius l (bs l)) }.

Definition contains (v : RQ) (f : N -> ball) := forall k, inb (Z.of_N k) v (f k).

Lemma overlap_of f : (exists v, contains v f) ->
  forall k l, QArith_base.Qle (Qabs (ball_center k (f k) - ball_center l (f l))) (ball_radius k (f k) + ball_radius l (f l)).
Proof.
  intros [v C] k l. destruct (C k) as [_ N1]. destruct (C l) as [_ N2].
  apply (Qle_of (R := CRealConstructive)). exact (near_dist _ _ _ _ _ N1 N2).
Qed.

(* the value v is only claimed to exist, so that it is not computed *)
Definition mkB (f : N -> ball) (b : N) (He : forall k, (0 <= e (f k) <= 4)%Z)
  (Hb : forall k, (Z.abs (m (f k)) <= Zpos (pw b) * Zpos (pw k))%Z) (Hv : exists v, contains v f) : BReal :=
  mkBReal f b He Hb (overlap_of f Hv).

(* the ball 0 of radius 0 stays exact *)
Definition round (j : N) (b : ball) : ball :=
  match m b, e b with
  | Z0, Z0 => bzero
  | _, _ => B (shr (Z.of_N j) (m b)) (shr_up (Z.of_N j) (e b) + 1)
  end.

Lemma round_cases j b : (m b = 0%Z /\ e b = 0%Z /\ round j b = bzero) \/
  round j b = B (shr (Z.of_N j) (m b)) (shr_up (Z.of_N j) (e b) + 1).
Proof. unfold round. destruct (m b), (e b); auto. Qed.

Lemma inb_round k j (v : RQ) b : inb (Z.of_N (k + j)) v b -> inb (Z.of_N k) v (round j b).
Proof.
  intros [E N]. assert (J : (0 <= Z.of_N j)%Z) by lia.
  destruct (round_cases j b) as [[M0 [E0 ->]]| ->].
  { split; [apply Z.le_refl|]. rewrite M0, E0 in N. apply (near_weaken _ _ _ _ _ N).
    unfold QArith_base.Qle, QArith_base.Qplus, Qminus, Qopp, Qabs. simpl. lia. }
  pose proof (shr_spec (Z.of_N j) J (m b)) as [S1 S2].
  pose proof (shr_up_spec (Z.of_N j) J (e b)) as U.
  rewrite Z.shiftl_1_l in S1, S2, U. rewrite <- pw_spec in S1, S2, U.
  set (s := shr (Z.of_N j) (m b)) in *. set (u := shr_up (Z.of_N j) (e b)) in *.
  split; [simpl; pose proof (Pos2Z.is_pos (pw j)); nia|].
  apply (near_weaken _ _ _ _ _ N). fold (pw (k + j)). fold (pw k). simpl m. simpl e.
  pose proof (pw_add k j) as A. pose proof (Pos2Z.is_pos (pw k)). pose proof (Pos2Z.is_pos (pw j)).
  unfold QArith_base.Qle, QArith_base.Qplus, Qminus, Qopp, Qabs. simpl. rewrite !Pos2Z.inj_mul, A.
  set (pk := Zpos (pw k)) in *. set (pj := Zpos (pw j)) in *.
  assert (D : (0 <= m b * pk + - s * (pk * pj) < pk * pj)%Z) by nia.
  fold s u. rewrite (Z.abs_eq (m b * pk + - s * (pk * pj))) by lia. nia.
Qed.

Lemma round_m j b c : (0 <= c)%Z -> (Z.abs (m b) <= c * Zpos (pw j))%Z -> (Z.abs (m (round j b)) <= c)%Z.
Proof.
  intros C H. destruct (round_cases j b) as [[_ [_ ->]]| ->]; [exact C|].
  pose proof (shr_spec (Z.of_N j) ltac:(lia) (m b)) as [S1 S2]. rewrite Z.shiftl_1_l, <- pw_spec in S1, S2.
  simpl m. set (s := shr (Z.of_N j) (m b)) in *. pose proof (Pos2Z.is_pos (pw j)). apply Z.abs_le. nia.
Qed.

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

Definition centers (x : BReal) (n : nat) : RQ := inject_Q (ball_center (N.of_nat n + 4) (bs x (N.of_nat n + 4))).

Lemma centers_fast x : fast_cauchy_neighboring (centers x).
Proof.
  intros n. unfold centers. rewrite inv2_npow_spec, <- inject_Q_minus, abs_inject_Q, <- nat_N_Z.
  apply archimedean.Qle. rewrite <- pw_Qpower.
  replace (N.of_nat n + 4)%N with (N.of_nat (S n) + 3)%N by lia. set (n' := N.of_nat (S n)).
  pose proof (overlap_Z x (n' + 4) (n' + 3)) as O.
  pose proof (bs_e x (n' + 4)). pose proof (bs_e x (n' + 3)).
  pose proof (pw_add n' 4) as P4. pose proof (pw_add n' 3) as P3.
  change (Zpos (pw 3)) with 8%Z in *. change (Zpos (pw 4)) with 16%Z in *.
  unfold ball_center. set (a := bs x (n' + 4)) in *. set (b := bs x (n' + 3)) in *.
  set (q4 := pw (n' + 4)) in *. set (q3 := pw (n' + 3)) in *. set (q := pw n') in *.
  unfold QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp, Qabs. simpl Qnum; simpl Qden. rewrite !Pos2Z.inj_mul.
  rewrite P4, P3 in *. pose proof (Pos2Z.is_pos q). nia.
Qed.

Definition toC (x : BReal) : RQ := proj1_sig (has_limit (centers x) (centers_fast x)).

Lemma toC_spec x n : abs (toC x - centers x n) <= npow inv2 n.
Proof. exact (proj2_sig (has_limit (centers x) (centers_fast x)) n). Qed.
End ToC.

Definition pw_level (eps : Q) : N := Z.to_N (Z.log2_up (Qceiling (/ eps))).

Lemma pw_level_spec eps : Qlt 0 eps -> QArith_base.Qle (1 # pw (pw_level eps)) eps.
Proof.
  intros E. unfold pw_level.
  pose proof (le_pow_log (/ eps)) as L.
  rewrite pw_Qpower, Z2N.id by apply Z.log2_up_nonneg.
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

Lemma contains_toC x : contains (toC x) (bs x).
Proof.
  intros k. split; [apply bs_e|]. apply near_closed. intros eps E.
  destruct (small_pw (eps * (1 # 2))) as [n Hn]; [lra|].
  assert (T : near (toC x) (ball_center (n + 4) (bs x (n + 4))) (1 # pw n)).
  { unfold near. pose proof (toC_spec x (N.to_nat n)) as T. unfold centers in T.
    rewrite inv2_npow_spec, N_nat_Z, N2Nat.id in T. rewrite pw_Qpower. exact T. }
  apply (near_weaken _ _ _ _ _ T).
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k). fold (ball_center k (bs x k)) (ball_radius k (bs x k)).
  pose proof (bs_overlap x (n + 4) k) as O. pose proof (radius_le x (n + 4)) as R.
  rewrite pw_quarter in R. lra.
Qed.

Lemma near_twice (u v : RQ) c r : near u c r -> near v c r -> abs (u - v) <= inject_Q (r + r).
Proof.
  unfold near. intros N1 N2. rewrite archimedean.Qplus.
  setoid_replace (u - v) with ((u - inject_Q c) + - (v - inject_Q c)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp. apply le_le_plus_le; auto.
Qed.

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
    change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k). lra. }
  assert (Z0 : abs (u - v) == 0) by (apply le_anti_sym; auto; apply abs_nonneg).
  apply (proj1 (abs_zero _)) in Z0. setoid_replace u with ((u - v) + v) by ring. rewrite Z0. ring.
Qed.

Lemma toC_contains x v : contains v (bs x) -> toC x == v.
Proof. intros C. apply (contains_eq _ _ (bs x)); auto. intros k. apply bs_e. apply contains_toC. Qed.

Lemma toC_mkB f b He Hb Hv v : contains v f -> toC (mkB f b He Hb Hv) == v.
Proof. exact (toC_contains (mkB f b He Hb Hv) v). Qed.

Lemma bound_of_value f v q b : (forall k, (e (f k) <= 4)%Z) -> contains v f -> abs v <= inject_Q (q # 1) ->
  (q + 4 <= Zpos (pw b))%Z -> forall k, (Z.abs (m (f k)) <= Zpos (pw b) * Zpos (pw k))%Z.
Proof.
  intros He C Hv Hb k. destruct (C k) as [_ N]. specialize (He k). unfold near in N.
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k) in N.
  assert (H : QArith_base.Qle (Qabs (m (f k) # pw k)) ((e (f k) # pw k) + (q # 1))).
  { apply (Qle_of (R := CRealConstructive)). rewrite <- abs_inject_Q, archimedean.Qplus.
    setoid_replace (inject_Q (m (f k) # pw k) : RQ) with (- (v - inject_Q (m (f k) # pw k)) + v) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp. apply le_le_plus_le; auto. }
  unfold QArith_base.Qle, QArith_base.Qplus, Qabs in H. simpl in H. rewrite ?Pos.mul_1_r, ?Pos2Z.inj_mul in H.
  pose proof (Pos2Z.is_pos (pw k)). nia.
Qed.

Lemma toC_bound x : abs (toC x) <= inject_Q ((Zpos (pw (bexp x)) + 4)%Z # 1).
Proof.
  destruct (contains_toC x 0%N) as [_ N]. pose proof (bs_e x 0%N). pose proof (bs_exp x 0%N) as M. unfold near in N.
  change (Z.to_pos (Z.shiftl 1 (Z.of_N 0%N))) with 1%positive in N. change (Zpos (pw 0%N)) with 1%Z in M.
  setoid_replace (toC x) with ((toC x - inject_Q (m (bs x 0) # 1)) + inject_Q (m (bs x 0) # 1)) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_inject_Q.
  apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ N (le_refl _))). rewrite <- archimedean.Qplus. apply archimedean.Qle.
  unfold QArith_base.Qle, QArith_base.Qplus, Qabs. simpl. lia.
Qed.
End Values.

Lemma shr_up_bounds j x : (0 <= x)%Z ->
  (0 <= shr_up (Z.of_N j) x /\ Zpos (pw j) * shr_up (Z.of_N j) x < x + Zpos (pw j))%Z.
Proof.
  intros X. assert (J : (0 <= Z.of_N j)%Z) by lia.
  pose proof (shr_up_spec (Z.of_N j) J x) as U. pose proof (shr_spec (Z.of_N j) J (- x)) as [_ S].
  rewrite Z.shiftl_1_l, <- pw_spec in U, S. pose proof (Pos2Z.is_pos (pw j)).
  unfold shr_up, shr in *. split; nia.
Qed.

Lemma round_e j b : (0 <= e b)%Z -> (e b <= 3 * Zpos (pw j))%Z -> (0 <= e (round j b) <= 4)%Z.
Proof.
  intros E0 E1. destruct (round_cases j b) as [[_ [_ ->]]| ->]; [simpl; lia|].
  destruct (shr_up_bounds j (e b) E0) as [U0 U1]. simpl. nia.
Qed.

(* a size bound from ball 0 *)
Lemma exp_of_ball0 f : (forall k, (0 <= e (f k) <= 4)%Z) ->
  (forall k l, QArith_base.Qle (Qabs (ball_center k (f k) - ball_center l (f l))) (ball_radius k (f k) + ball_radius l (f l))) ->
  forall k, (Z.abs (m (f k)) <= Zpos (pw (Z.to_N (Z.log2_up (Z.abs (m (f 0%N)) + 8)))) * Zpos (pw k))%Z.
Proof.
  intros He Ho k. specialize (Ho k 0%N). pose proof (He k). pose proof (He 0%N).
  unfold QArith_base.Qle, ball_center, ball_radius, Qminus, QArith_base.Qplus, Qopp, Qabs in Ho.
  change (pw 0) with 1%positive in Ho. cbn [Qnum Qden] in Ho. rewrite ?Pos.mul_1_r, ?Z.mul_1_r in Ho.
  assert (B : (Z.abs (m (f 0%N)) + 8 <= Zpos (pw (Z.to_N (Z.log2_up (Z.abs (m (f 0%N)) + 8)))))%Z).
  { rewrite pw_spec, Z2N.id by apply Z.log2_up_nonneg. apply Z.log2_up_le_pow2; lia. }
  pose proof (Pos2Z.is_pos (pw k)). nia.
Qed.

Section Ops.
Local Open Scope algebra_scope.
Add Ring RQRing2 : (ComRingTheory (A := RQ)).

Lemma contains_round j (v : RQ) g : (forall k, inb (Z.of_N (k + j)) v (g k)) ->
  contains v (fun k => round j (g k)).
Proof. intros G k. apply inb_round, G. Qed.

(* 0 is exact *)
Definition ofQ_ball (q : Q) (k : N) : ball := match Qnum q with Z0 => bzero | _ => of_Q (Z.of_N k) q end.
Definition ofQ_exp (q : Q) : N := Z.to_N (Z.log2_up (Z.abs (Qnum q) / Zpos (Qden q) + 1)).

Lemma ofQ_e q k : (0 <= e (ofQ_ball q k) <= 4)%Z.
Proof. unfold ofQ_ball. destruct (Qnum q); simpl; lia. Qed.
Lemma ofQ_in q : contains (inject_Q q) (ofQ_ball q).
Proof.
  intros k. unfold ofQ_ball. destruct (Qnum q) eqn:E; try (apply inb_of_Q; lia).
  split; [apply Z.le_refl|]. apply near_inject_Q. destruct q as [a d]. simpl in E. subst a.
  unfold QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp, Qabs. simpl. lia.
Qed.
Lemma ofQ_exp_spec q k : (Z.abs (m (ofQ_ball q k)) <= Zpos (pw (ofQ_exp q)) * Zpos (pw k))%Z.
Proof.
  destruct q as [a d]. unfold ofQ_exp. cbn [Qnum Qden]. set (c := (Z.abs a / Zpos d)%Z).
  assert (C0 : (0 <= c)%Z) by (apply Z.div_pos; lia).
  assert (C1 : (Z.abs a < Zpos d * (c + 1))%Z).
  { pose proof (Z.mod_pos_bound (Z.abs a) (Zpos d) ltac:(lia)). pose proof (Z.div_mod (Z.abs a) (Zpos d) ltac:(lia)). fold c in H0. lia. }
  assert (C2 : (c + 1 <= Zpos (pw (Z.to_N (Z.log2_up (c + 1)))))%Z).
  { rewrite pw_spec, Z2N.id by apply Z.log2_up_nonneg. apply Z.log2_up_le_pow2; lia. }
  pose proof (Pos2Z.is_pos (pw k)) as P.
  apply (Z.le_trans _ ((c + 1) * Zpos (pw k))); [|nia].
  unfold ofQ_ball. cbn [Qnum]. assert (F : (Z.abs (m (of_Q (Z.of_N k) (a # d))) <= (c + 1) * Zpos (pw k))%Z).
  { unfold of_Q. cbn [m]. unfold Qfloor, QArith_base.Qmult, QArith_base.inject_Z. cbn [Qnum Qden]. rewrite Pos.mul_1_r.
    rewrite Z.shiftl_1_l, <- pw_spec. set (p := Zpos (pw k)) in *.
    pose proof (Z.mod_pos_bound (a * p) (Zpos d) ltac:(lia)). pose proof (Z.div_mod (a * p) (Zpos d) ltac:(lia)).
    set (f := (a * p / Zpos d)%Z) in *. assert (A : (Z.abs (a * p) < Zpos d * ((c + 1) * p))%Z).
    { rewrite Z.abs_mul, (Z.abs_eq p) by lia. rewrite Z.mul_assoc. apply Z.mul_lt_mono_pos_r; [apply P|exact C1]. }
    set (X := ((c + 1) * p)%Z) in *. apply Z.abs_lt in A. clearbody X. apply Z.abs_le. split; nia. }
  destruct a; [simpl; nia|exact F|exact F].
Qed.
Lemma ofQ_ex q : exists v, contains v (ofQ_ball q).
Proof. exists (inject_Q q). apply ofQ_in. Qed.
Definition cinject_Q (q : Q) : BReal := mkB _ _ (ofQ_e q) (ofQ_exp_spec q) (ofQ_ex q).
Definition czero : BReal := cinject_Q 0.
Definition cone : BReal := cinject_Q 1.

Definition addball x y k := round 2 (badd (bs x (k + 2)) (bs y (k + 2))).

Lemma add_e x y k : (0 <= e (addball x y k) <= 4)%Z.
Proof.
  pose proof (bs_e x (k + 2)). pose proof (bs_e y (k + 2)).
  apply round_e; simpl; change (Zpos (pw 2)) with 4%Z; lia.
Qed.
Lemma add_exp x y k : (Z.abs (m (addball x y k)) <= Zpos (pw (N.max (bexp x) (bexp y) + 1)) * Zpos (pw k))%Z.
Proof.
  apply round_m; [lia|]. pose proof (bs_exp x (k + 2)) as X. pose proof (bs_exp y (k + 2)) as Y.
  pose proof (pw_mono _ _ (N.le_max_l (bexp x) (bexp y))). pose proof (pw_mono _ _ (N.le_max_r (bexp x) (bexp y))).
  rewrite <- Z.mul_assoc, <- (pw_add k 2), (pw_add _ 1). change (Zpos (pw 1)) with 2%Z. cbn [m badd].
  pose proof (Pos2Z.is_pos (pw (k + 2))). nia.
Qed.
Lemma add_in x y : contains (toC x + toC y) (addball x y).
Proof. apply (contains_round 2). intros k. apply inb_add; apply contains_toC. Qed.
Lemma add_ex x y : exists v, contains v (addball x y).
Proof. exists (toC x + toC y). apply add_in. Qed.
Definition cadd x y : BReal := mkB _ _ (add_e x y) (add_exp x y) (add_ex x y).

Lemma opp_e x k : (0 <= e (bneg (bs x k)) <= 4)%Z.
Proof. apply (bs_e x k). Qed.
Lemma opp_exp x k : (Z.abs (m (bneg (bs x k))) <= Zpos (pw (bexp x)) * Zpos (pw k))%Z.
Proof. cbn [m bneg]. rewrite Z.abs_opp. apply bs_exp. Qed.
Lemma opp_in x : contains (- toC x) (fun k => bneg (bs x k)).
Proof. intros k. apply inb_neg, contains_toC. Qed.
Lemma opp_ex x : exists v, contains v (fun k => bneg (bs x k)).
Proof. exists (- toC x). apply opp_in. Qed.
Definition copp x : BReal := mkB _ _ (opp_e x) (opp_exp x) (opp_ex x).

(* y is not evaluated if x is exactly 0 *)
Definition mulball x y k :=
  let a := bs x (k + (bexp y + 3)) in
  match m a, e a with
  | Z0, Z0 => bzero
  | _, _ => let b := bs y (k + (bexp x + 3)) in
    round (k + (bexp x + bexp y + 6)) (B (m a * m b) (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b))
  end.

Lemma mulball_eq x y k : mulball x y k =
  let a := bs x (k + (bexp y + 3)) in let b := bs y (k + (bexp x + 3)) in
  round (k + (bexp x + bexp y + 6)) (B (m a * m b) (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)).
Proof.
  unfold mulball. destruct (bs x _) as [[|p|p] [|q|q]]; cbn [m e]; try reflexivity.
  unfold round. cbn [m e]. rewrite Z.mul_0_r. reflexivity.
Qed.

Lemma mul_e x y k : (0 <= e (mulball x y k) <= 4)%Z.
Proof.
  rewrite mulball_eq. cbv zeta.
  pose proof (bs_e x (k + (bexp y + 3))). pose proof (bs_e y (k + (bexp x + 3))).
  pose proof (bs_exp x (k + (bexp y + 3))) as X. pose proof (bs_exp y (k + (bexp x + 3))) as Y.
  replace (k + (bexp x + bexp y + 6))%N with (k + (bexp x + (bexp y + 6)))%N by lia.
  rewrite !pw_add in *. change (Zpos (pw 3)) with 8%Z in *.
  set (a := bs x _) in *. set (b := bs y _) in *.
  pose proof (Pos2Z.is_pos (pw k)). pose proof (Pos2Z.is_pos (pw (bexp x))). pose proof (Pos2Z.is_pos (pw (bexp y))).
  set (pk := Zpos (pw k)) in *. set (px := Zpos (pw (bexp x))) in *. set (py := Zpos (pw (bexp y))) in *.
  assert (T : (1 <= pk * (px * py))%Z) by nia.
  assert (A : (Z.abs (m a) * e b <= px * (pk * (py * 8)) * 4)%Z) by (apply Z.mul_le_mono_nonneg; lia).
  assert (B : (Z.abs (m b) * e a <= py * (pk * (px * 8)) * 4)%Z) by (apply Z.mul_le_mono_nonneg; lia).
  assert (C : (0 <= e a * e b <= 16)%Z) by nia.
  apply round_e; cbn [e]; [nia|]. rewrite !pw_add. change (Zpos (pw 6)) with 64%Z. fold pk px py.
  set (t := (pk * (px * py))%Z) in *. replace (px * (pk * (py * 8)) * 4)%Z with (32 * t)%Z in A by (unfold t; ring).
  replace (py * (pk * (px * 8)) * 4)%Z with (32 * t)%Z in B by (unfold t; ring).
  replace (3 * (pk * (px * (py * 64))))%Z with (192 * t)%Z by (unfold t; ring). lia.
Qed.

Lemma mul_exp x y k : (Z.abs (m (mulball x y k)) <= Zpos (pw (bexp x + bexp y)) * Zpos (pw k))%Z.
Proof.
  rewrite mulball_eq. apply round_m; [lia|]. cbn [m]. rewrite Z.abs_mul.
  pose proof (bs_exp x (k + (bexp y + 3))) as X. pose proof (bs_exp y (k + (bexp x + 3))) as Y.
  apply (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg _ _ _ _ (Z.abs_nonneg _) X (Z.abs_nonneg _) Y)).
  replace (k + (bexp x + bexp y + 6))%N with (k + (bexp x + (bexp y + (3 + 3))))%N by lia. rewrite !pw_add. apply Z.eq_le_incl. ring.
Qed.

Lemma mul_in x y : contains (toC x * toC y) (mulball x y).
Proof.
  intros k. rewrite mulball_eq. cbv zeta. apply inb_round.
  destruct (contains_toC x (k + (bexp y + 3))%N) as [Ex Nx]. destruct (contains_toC y (k + (bexp x + 3))%N) as [Ey Ny].
  set (a := bs x _) in *. set (b := bs y _) in *.
  split; [cbn [e]; nia|]. apply (near_weaken _ _ _ _ _ (near_mul _ _ _ _ _ _ Nx Ny)). cbn [m e].
  change (Z.to_pos (Z.shiftl 1 (Z.of_N ?n))) with (pw n).
  assert (P : pw (k + (k + (bexp x + bexp y + 6))) = Pos.mul (pw (k + (bexp y + 3))) (pw (k + (bexp x + 3)))).
  { apply Pos2Z.inj. rewrite Pos2Z.inj_mul, <- pw_add. do 2 f_equal. lia. }
  rewrite P. set (p := pw (k + (bexp y + 3))). set (q := pw (k + (bexp x + 3))).
  unfold QArith_base.Qmult, Qabs. cbn [Qnum Qden]. apply Qabs_self_le.
  unfold QArith_base.Qle, QArith_base.Qplus. cbn [Qnum Qden]. rewrite !Pos2Z.inj_mul. apply Z.eq_le_incl. ring.
Qed.
Lemma mul_ex x y : exists v, contains v (mulball x y).
Proof. exists (toC x * toC y). apply mul_in. Qed.
Definition cmul x y : BReal := mkB _ _ (mul_e x y) (mul_exp x y) (mul_ex x y).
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
Lemma abs_exp x k : (Z.abs (m (babs (bs x k))) <= Zpos (pw (bexp x)) * Zpos (pw k))%Z.
Proof. cbn [m babs]. rewrite Z.abs_involutive. apply bs_exp. Qed.
Lemma abs_ex x : exists v, contains v (fun k => babs (bs x k)).
Proof. exists (abs (toC x)). apply abs_in. Qed.
Definition cabs x : BReal := mkB _ _ (abs_e x) (abs_exp x) (abs_ex x).

Lemma half_pw k a : Qeq (a # pw (k + 1)) ((a # pw k) * (1 # 2)).
Proof.
  unfold Qeq, QArith_base.Qmult. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul, pw_add. change (Zpos (pw 1)) with 2%Z. lia.
Qed.

Lemma inb_half k (v : RQ) b : inb (Z.of_N k) v b -> inb (Z.of_N (k + 1)) (v * inject_Q (1 # 2)) b.
Proof.
  intros [E N]. split; auto.
  assert (H2 : near (inject_Q (1 # 2) : RQ) (1 # 2) 0) by (apply near_inject_Q; unfold QArith_base.Qle; simpl; lia).
  apply (near_weaken _ _ _ _ _ (near_mul _ _ _ _ _ _ N H2)).
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k).
  change (Z.to_pos (Z.shiftl 1 (Z.of_N (k + 1)))) with (pw (k + 1)).
  rewrite !half_pw. apply Qabs_self_le. rewrite !Qmult_0_r. change (Qabs (1 # 2)) with (1 # 2). lra.
Qed.

Lemma half_e x k : (0 <= e (round 1 (bs x k)) <= 4)%Z.
Proof. pose proof (bs_e x k). apply round_e; change (Zpos (pw 1)) with 2%Z; lia. Qed.
Lemma half_in x : contains (toC x * inject_Q (1 # 2)) (fun k => round 1 (bs x k)).
Proof. apply contains_round. intros k. apply inb_half, contains_toC. Qed.
Lemma half_exp x k : (Z.abs (m (round 1 (bs x k))) <= Zpos (pw (bexp x)) * Zpos (pw k))%Z.
Proof. apply round_m; [lia|]. pose proof (bs_exp x k). change (Zpos (pw 1)) with 2%Z. nia. Qed.
Lemma half_ex x : exists v, contains v (fun k => round 1 (bs x k)).
Proof. exists (toC x * inject_Q (1 # 2)). apply half_in. Qed.
Definition chalf x : BReal := mkB _ _ (half_e x) (half_exp x) (half_ex x).

Definition cmax x y : BReal := chalf (cadd (cadd x y) (cabs (cadd y (copp x)))).

Definition ofC_ball (c : RQ) (k : N) : ball :=
  B (m (of_Q (Z.of_N k) (seq c (- Z.of_N k - 1)))) 2.

Lemma ofC_e c k : (0 <= e (ofC_ball c k) <= 4)%Z.
Proof. simpl. lia. Qed.

Lemma ofC_in c : contains c (ofC_ball c).
Proof.
  intros k. split; [simpl; lia|].
  assert (N : near c (seq c (- Z.of_N k - 1)) (2 ^ (- Z.of_N k - 1))) by apply CReal_cv_self'.
  apply (near_weaken _ _ _ _ _ N).
  pose proof (of_Q_round (Z.of_N k) (N2Z.is_nonneg k) (seq c (- Z.of_N k - 1))) as R.
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k) in *.
  assert (P : Qeq (2 ^ (- Z.of_N k - 1)) ((1 # pw k) * (1 # 2))).
  { replace (- Z.of_N k - 1)%Z with (- Z.of_N (k + 1))%Z by lia. rewrite <- pw_Qpower.
    unfold Qeq, QArith_base.Qmult. simpl Qnum; simpl Qden. rewrite Pos2Z.inj_mul, pw_add. change (Zpos (pw 1)) with 2%Z. lia. }
  rewrite P. cbn [m e ofC_ball of_Q].
  assert (T : Qeq (2 # pw k) ((1 # pw k) + (1 # pw k))).
  { unfold Qeq, QArith_base.Qplus. simpl Qnum; simpl Qden. rewrite Pos2Z.inj_mul. lia. }
  rewrite T. pose proof (Qle_refl (1 # pw k)). 
  assert (QArith_base.Qle 0 (1 # pw k)) by (unfold QArith_base.Qle; simpl; lia). lra.
Qed.
End MoreOps.

Section Hom.
Local Open Scope algebra_scope.
Add Ring RQRing4 : (ComRingTheory (A := RQ)).

Lemma toC_inject_Q q : toC (cinject_Q q) == inject_Q q. Proof. apply toC_mkB, ofQ_in. Qed.
Lemma toC_zero : toC czero == 0.            Proof. unfold czero. rewrite toC_inject_Q. apply Q0. Qed.
Lemma toC_one : toC cone == 1.              Proof. unfold cone. rewrite toC_inject_Q. apply Q1. Qed.
Lemma toC_add x y : toC (cadd x y) == toC x + toC y. Proof. apply toC_mkB, add_in. Qed.
Lemma toC_opp x : toC (copp x) == - toC x.  Proof. apply toC_mkB, opp_in. Qed.
Lemma toC_mul x y : toC (cmul x y) == toC x * toC y. Proof. apply toC_mkB, mul_in. Qed.
Lemma toC_abs x : toC (cabs x) == abs (toC x). Proof. apply toC_mkB, abs_in. Qed.
Lemma toC_half x : toC (chalf x) == toC x * inject_Q (1 # 2). Proof. apply toC_mkB, half_in. Qed.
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

Definition invball (y : BReal) (k : N) : ball :=
  B (m (of_Q (Z.of_N k) (/ ball_center (k + 3) (bs y (k + 3)%N)))) 2.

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
  pose proof (contains_toC y (k + 3)%N) as [E N].
  change (Z.to_pos (Z.shiftl 1 (Z.of_N (k + 3)))) with (pw (k + 3)) in N.
  fold (ball_center (k + 3) (bs y (k + 3)%N)) (ball_radius (k + 3) (bs y (k + 3)%N)) in N.
  set (c := ball_center (k + 3) (bs y (k + 3)%N)) in *. set (r := ball_radius (k + 3) (bs y (k + 3)%N)) in *.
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
  pose proof (of_Q_round (Z.of_N k) (N2Z.is_nonneg k) (/ c)) as O.
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k) in *. cbn [m e invball of_Q]. fold c.
  assert (T : Qeq (2 # pw k) ((1 # pw k) + (1 # pw k))).
  { unfold Qeq, QArith_base.Qplus. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. lia. }
  rewrite T. lra.
Qed.

Lemma one_le_max x : 1 <= toC (cmax cone x).
Proof. rewrite toC_max, toC_one. apply max_left. Qed.

Lemma inv_le_1 (Y : RQ) : 1 <= Y -> inv_approx Y <= 1.
Proof.
  intros Y1. rewrite <- (inv_approx_spec _ Y1), <- (mul1 (inv_approx Y)) at 1. rewrite (mulC Y).
  apply mul_le_compat_pos; [apply inv_approx_pos, Y1|exact Y1].
Qed.

Lemma inv_exp x k : (Z.abs (m (invball (cmax cone x) k)) <= Zpos (pw 3) * Zpos (pw k))%Z.
Proof.
  pose proof (one_le_max x) as Y1.
  apply (bound_of_value _ (inv_approx (toC (cmax cone x))) 1); [intros j; apply inv_e|apply inv_in, Y1| |reflexivity || discriminate].
  rewrite abs_pos by apply inv_approx_pos, Y1. rewrite (Q1 : inject_Q (1 # 1) == _). apply inv_le_1, Y1.
Qed.

Lemma inv_ex x : exists v, contains v (invball (cmax cone x)).
Proof. exists (inv_approx (toC (cmax cone x))). apply inv_in, one_le_max. Qed.

Definition cinv x : BReal := mkB _ 3 (inv_e (cmax cone x)) (inv_exp x) (inv_ex x).

Lemma toC_inv x : toC (cinv x) == inv_approx (toC (cmax cone x)).
Proof. apply toC_mkB, inv_in, one_le_max. Qed.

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

(* the limit, computed on balls: ball k is ball k + 2 of xn (k - 1), widened by 2^-(k-1) *)
Definition limball (xn : nat -> BReal) (k : N) : ball :=
  let b := bs (xn (pred (N.to_nat k))) (k + 2)%N in round 2 (B (m b) (e b + 8)).

Lemma lim_e xn k : (0 <= e (limball xn k) <= 4)%Z.
Proof.
  unfold limball. pose proof (bs_e (xn (pred (N.to_nat k))) (k + 2)%N).
  apply round_e; simpl; change (Zpos (pw 2)) with 4%Z; lia.
Qed.

Lemma pred_pw k : QArith_base.Qle (2 ^ (- Z.of_nat (pred (N.to_nat k)))) (8 # pw (k + 2)).
Proof.
  replace (Z.of_nat (pred (N.to_nat k))) with (Z.of_N (N.pred k)) by lia. rewrite <- pw_Qpower.
  unfold QArith_base.Qle. cbn [Qnum Qden]. rewrite pw_add. change (Zpos (pw 2)) with 4%Z.
  assert (H : (Zpos (pw k) <= Zpos (pw (N.pred k + 1)))%Z) by (apply pw_mono; lia).
  rewrite pw_add in H. change (Zpos (pw 1)) with 2%Z in H. lia.
Qed.

Lemma lim_in xn L : (forall n, abs (L - toC (xn n)) <= npow inv2 n) -> contains L (limball xn).
Proof.
  intros HL k. unfold limball. apply inb_round.
  set (x := xn (pred (N.to_nat k))). destruct (contains_toC x (k + 2)%N) as [E N].
  split; [cbn [e]; lia|]. unfold near in *. cbn [m e].
  specialize (HL (pred (N.to_nat k))). fold x in HL. rewrite inv2_npow_spec in HL.
  setoid_replace (L - inject_Q (m (bs x (k + 2)%N) # Z.to_pos (Z.shiftl 1 (Z.of_N (k + 2)))))
    with ((L - toC x) + (toC x - inject_Q (m (bs x (k + 2)%N) # Z.to_pos (Z.shiftl 1 (Z.of_N (k + 2)))))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ HL N)).
  rewrite <- archimedean.Qplus. apply archimedean.Qle.
  apply (Qle_trans _ _ _ (Qplus_le_compat _ _ _ _ (pred_pw k) (Qle_refl _))).
  change (Z.to_pos (Z.shiftl 1 (Z.of_N (k + 2)))) with (pw (k + 2)).
  unfold QArith_base.Qle, QArith_base.Qplus. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul. nia.
Qed.

Lemma lim_exp xn (H : exists L, forall n, abs (L - toC (xn n)) <= npow inv2 n) k :
  (Z.abs (m (limball xn k)) <= Zpos (pw (bexp (xn 0%nat) + 4)) * Zpos (pw k))%Z.
Proof.
  destruct H as [L HL].
  apply (bound_of_value _ L (Zpos (pw (bexp (xn 0%nat))) + 5)); [intros j; apply lim_e|apply lim_in, HL| |].
  - setoid_replace L with ((L - toC (xn 0%nat)) + toC (xn 0%nat)) by ring.
    apply (le_trans _ _ _ (abs_triangle _ _)). apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ (HL 0%nat) (toC_bound _))).
    change (npow inv2 0) with (1 : RQ).
    rewrite <- (Q1 : inject_Q 1 == (1 : RQ)), <- archimedean.Qplus. apply archimedean.Qle.
    unfold QArith_base.Qle, QArith_base.Qplus. cbn [Qnum Qden]. lia.
  - rewrite pw_add. change (Zpos (pw 4)) with 16%Z. lia.
Qed.
Lemma lim_ex xn (H : exists L, forall n, abs (L - toC (xn n)) <= npow inv2 n) : exists v, contains v (limball xn).
Proof. destruct H as [L HL]. exists L. apply lim_in, HL. Qed.
Definition climit xn (H : exists L, forall n, abs (L - toC (xn n)) <= npow inv2 n) : BReal :=
  mkB _ _ (lim_e xn) (lim_exp xn H) (lim_ex xn H).

(** * The instance of ConstructiveReals *)
(* Every function that returns a level of a gap computes it from balls and rationals;
   only find_gap, the field CRltEpsilon, searches k = 0, 1, 2, ... *)

Definition ball_upper (x : BReal) k : Q := (ball_center k (bs x k) + ball_radius k (bs x k))%Q.
Definition ball_lower (x : BReal) k : Q := (ball_center k (bs x k) - ball_radius k (bs x k))%Q.

Definition gap (x y : BReal) (k : N) : Prop := QArith_base.Qlt (ball_upper x k) (ball_lower y k).

Definition gap_dec x y k : {gap x y k} + {~ gap x y k} :=
  match Qlt_le_dec (ball_upper x k) (ball_lower y k) with
  | left H => left H
  | right H => right (Qle_not_lt _ _ H)
  end.

Definition blt (x y : BReal) : Set := { k : N | gap x y k }.

Lemma ex_of_nat (P : N -> Prop) : (exists k, P k) -> exists n, P (N.of_nat n).
Proof. intros [k H]. exists (N.to_nat k). rewrite N2Nat.id. exact H. Qed.

Definition find_gap x y (H : exists k, gap x y k) : blt x y :=
  let (n, G) := constructive_indefinite_ground_description_nat (fun n => gap x y (N.of_nat n))
    (fun n => gap_dec x y (N.of_nat n)) (ex_of_nat _ H) in exist _ (N.of_nat n) G.

Section Values.
Local Open Scope algebra_scope.
Add Ring RQRing : (ComRingTheory (A := RQ)).

Lemma toC_upper x k : toC x <= inject_Q (ball_upper x k).
Proof.
  destruct (contains_toC x k) as [_ N]. unfold near in N.
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k) in N.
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
  change (Z.to_pos (Z.shiftl 1 (Z.of_N k))) with (pw k) in N.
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

Lemma gap_of x y (a b : Q) k : CRle _ (toC x) (CR_of_Q _ a) -> CRle _ (CR_of_Q _ b) (toC y) ->
  QArith_base.Qlt a b -> QArith_base.Qle (1 # pw k) ((b - a) * (1 # 32)) -> gap x y k.
Proof.
  intros A B L K. pose proof (Q_le_of _ _ _ (toC_lower x k) A). pose proof (Q_le_of _ _ _ B (toC_upper y k)).
  pose proof (width_le x k). pose proof (width_le y k). unfold gap. lra.
Qed.

Lemma pos32 a b : QArith_base.Qlt a b -> QArith_base.Qlt 0 ((b - a) * (1 # 32)).
Proof. intros. lra. Qed.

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

Definition gap_level x y k : N := pw_level ((ball_lower y k - ball_upper x k) * (1 # 16)).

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

Definition blt_cotrans x y z (H : blt x z) : blt x y + blt y z :=
  let k := proj1_sig H in let K := gap_level x z k in
  match Qlt_le_dec ((ball_upper x k + ball_lower z k) * (1 # 2)) (ball_center K (bs y K)) with
  | left C => inl (gap_by x y _ _ (toC_upper x k) (toC_lower y K) (cotrans_left x y z k (proj2_sig H) C))
  | right C => inr (gap_by y z _ _ (toC_upper y K) (toC_lower z k) (cotrans_right x y z k (proj2_sig H) C))
  end.

Definition bltProp x y : Prop := exists k, gap x y k.

Definition blt_forget x y (H : blt x y) : bltProp x y := ex_intro _ (proj1_sig H) (proj2_sig H).

Definition blt_disjunct a b c d (H : bltProp a b \/ bltProp c d) : blt a b + blt c d.
Proof.
  assert (E : exists k, gap a b k \/ gap c d k) by (destruct H as [[k G]|[k G]]; exists k; auto).
  apply ex_of_nat in E.
  assert (Dec : forall k, {gap a b k \/ gap c d k} + {~ (gap a b k \/ gap c d k)}).
  { intros k. destruct (gap_dec a b k), (gap_dec c d k); tauto. }
  destruct (constructive_indefinite_ground_description_nat _ (fun n => Dec (N.of_nat n)) E) as [n Gk]. set (k := N.of_nat n) in *.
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

Lemma zero_ball k : bs (cinject_Q 0) k = bzero.
Proof. reflexivity. Qed.

Lemma lower_pos x k : gap (cinject_Q 0) x k -> QArith_base.Qlt 0 (ball_lower x k).
Proof.
  unfold gap, ball_upper. rewrite zero_ball.
  change (ball_center k bzero) with (0 # pw k). change (ball_radius k bzero) with (0 # pw k).
  assert (Z0 : Qeq (0 # pw k) 0) by reflexivity. lra.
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

Definition bQ_dense x y (H : blt x y) :
  { q : Q & prod (blt x (cinject_Q q)) (blt (cinject_Q q) y) } :=
  let k := proj1_sig H in let q := ((ball_upper x k + ball_lower y k) * (1 # 2))%Q in
  existT _ q
    (gap_by _ _ _ _ (toC_upper x k) (ge_eq _ _ (toC_inject_Q q)) (mid_left _ _ (proj2_sig H)),
     gap_by _ _ _ _ (le_eq _ _ (toC_inject_Q q)) (toC_lower y k) (mid_right _ _ (proj2_sig H))).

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

Definition br_two_pow (k : N) : BReal := cinject_Q (Z.pos (pw k) # 1).

(* 1/x for x >= 2^-k, through the inverse of max 1 y for y = 2^k x >= 1 *)
Definition pos_inv (k : N) (x : BReal) : BReal := cmul (br_two_pow k) (cinv (cmul (br_two_pow k) x)).

Lemma gap_zero_pos x k : gap (cinject_Q 0) x k -> 1 <= toC (cmul (br_two_pow k) x).
Proof.
  intros G. apply lower_pos in G.
  rewrite toC_mul. unfold br_two_pow. rewrite toC_inject_Q.
  apply (le_trans _ (inject_Q (Z.pos (pw k) # 1) * inject_Q (1 # pw k))).
  - rewrite <- archimedean.Qmult, <- Q1. apply archimedean.Qle. unfold QArith_base.Qle, QArith_base.Qmult. simpl. lia.
  - apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle; unfold QArith_base.Qle; simpl; lia|].
    refine (le_trans _ _ _ _ (toC_lower x k)). apply archimedean.Qle.
    unfold ball_lower, ball_center, ball_radius, QArith_base.Qlt, QArith_base.Qle, Qminus, QArith_base.Qplus, Qopp in *.
    cbn [Qnum Qden] in *. rewrite Pos2Z.inj_mul. set (pk := Zpos (pw k)) in *.
    assert (P : (0 < pk)%Z) by reflexivity. assert ((1 <= m (bs x k) - e (bs x k))%Z) by nia. nia.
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

Lemma inv2_pow n : npow (inv2 : RQ) n == inject_Q (1 # pw (N.of_nat n)).
Proof. rewrite inv2_npow_spec, pw_Qpower, nat_N_Z. reflexivity. Qed.

Lemma climit_spec s H n : abs (toC (climit s H) - toC (s n)) <= inject_Q (1 # pw (N.of_nat n)).
Proof.
  unfold climit. destruct (H) as [L HL]. rewrite (toC_mkB _ _ _ _ _ _ (lim_in s L HL)), <- inv2_pow. apply HL.
Qed.

Section Sub.
Variables (xn : nat -> BReal) (C : bcauchy xn).
Let start k := proj1_sig (C (pw (N.of_nat k))).

Fixpoint idx (k : nat) : nat :=
  match k with O => Nat.max (start 0) (start 1) | S k => Nat.max (idx k) (start (S (S k))) end.

Lemma idx_ge k : (start (S k) <= idx k)%nat.
Proof. destruct k; simpl; lia. Qed.

Lemma idx_ge_0 k : (start 0 <= idx k)%nat.
Proof. induction k; simpl; lia. Qed.

Lemma idx_mono k l : (k <= l)%nat -> (idx k <= idx l)%nat.
Proof. induction 1; simpl; lia. Qed.

Lemma cauchy_values i j k : (start k <= i)%nat -> (start k <= j)%nat ->
  abs (toC (xn i) - toC (xn j)) <= inject_Q (1 # pw (N.of_nat k)).
Proof.
  intros I J. pose proof (proj2_sig (C (pw (N.of_nat k))) i j I J) as B. apply ble_toC in B.
  rewrite toC_abs, toC_add, toC_opp, toC_inject_Q in B. exact B.
Qed.

Lemma sub_fast : fast_cauchy_neighboring (fun k => toC (xn (idx k))).
Proof.
  intros k. rewrite inv2_pow.
  apply cauchy_values; [apply (Nat.le_trans _ _ _ (idx_ge k)), idx_mono; lia|apply idx_ge].
Qed.

Lemma start_limit : exists L, forall n, abs (L - toC (xn (start n))) <= npow inv2 n.
Proof.
  exists (proj1_sig (has_limit _ sub_fast)). intros n. pose proof (proj2_sig (has_limit _ sub_fast)) as HL.
  set (L := proj1_sig _) in *. rewrite inv2_pow. apply le_closed. intros eps E. rewrite <- archimedean.Qplus.
  destruct (small_pw eps E) as [k Hk]. set (i := (n + N.to_nat k)%nat).
  setoid_replace (L - toC (xn (start n))) with ((toC (xn (idx i)) - toC (xn (start n))) + (L - toC (xn (idx i)))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite archimedean.Qplus. apply le_le_plus_le.
  - apply cauchy_values; [|lia]. destruct n as [|n]; [apply idx_ge_0|].
    apply (Nat.le_trans _ _ _ (idx_ge n)), idx_mono. unfold i. lia.
  - apply (le_trans _ _ _ (HL i)). rewrite inv2_pow. apply archimedean.Qle. apply (Qle_trans _ (1 # pw k)); [|exact Hk].
    pose proof (pw_mono k (N.of_nat i) ltac:(unfold i; lia)). unfold QArith_base.Qle. cbn [Qnum Qden]. lia.
Qed.

Definition blimit : BReal := climit (fun k => xn (start k)) start_limit.

Definition blimit_cv : bcv xn blimit.
Proof.
  intros p. destruct (small_pw ((1 # p) * (1 # 2))%Q) as [k' Hk]; [reflexivity|].
  set (k := N.to_nat k'). replace k' with (N.of_nat k) in Hk by apply N2Nat.id. clearbody k. clear k'.
  exists (start k). intros i I. apply ble_of. rewrite toC_abs, toC_add, toC_opp, toC_inject_Q.
  setoid_replace (toC (xn i) - toC blimit) with ((toC (xn i) - toC (xn (start k))) + - (toC blimit - toC (xn (start k)))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)). rewrite abs_opp.
  apply (le_trans _ (inject_Q (1 # pw (N.of_nat k)) + inject_Q (1 # pw (N.of_nat k)))).
  - apply le_le_plus_le; [|exact (climit_spec (fun k => xn (start k)) start_limit k)].
    apply cauchy_values; lia.
  - rewrite <- archimedean.Qplus. apply archimedean.Qle.
    lra.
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

Notation BR := (CRcarrier BRealConstructive).

Lemma toC_absR (x : BR) : toC (abs x) == abs (toC x).
Proof. apply toC_abs. Qed.
Lemma toC_minusR (x y : BR) : toC (x - y) == toC x - toC y.
Proof. change (toC (cadd x (copp y)) == toC x - toC y). rewrite toC_add, toC_opp. reflexivity. Qed.
Lemma toC_inject_QR q : toC (inject_Q q : BR) == inject_Q q.
Proof. apply toC_inject_Q. Qed.

Lemma inb_toC w (x : BR) b : @inb BRealConstructive w x b <-> @inb CRealConstructive w (toC x) b.
Proof.
  unfold inb, near. split; intros [E N]; split; auto.
  - apply ble_toC in N. rewrite toC_absR, toC_minusR, !toC_inject_QR in N. exact N.
  - apply ble_toC. rewrite toC_absR, toC_minusR, !toC_inject_QR. exact N.
Qed.
