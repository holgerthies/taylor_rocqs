(* Steps and runs on balls, and their soundness: a ball step encloses the exact step, the
   value of the solution germ (sol_value of odederivative.v), when the balls of the
   right-hand side, the derivative polynomials and the initial value enclose the real ones
   (step_sound); a ball run encloses the exact trajectory real_run (run_sound). *)
From Stdlib Require Import Psatz List ZArith QArith Qabs Qminmax Qround.
From Stdlib Require Import Setoid Classes.SetoidClass.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple polynomial combinatorics polyivp liederiv formalsolution.
Require Import odederivative ball transfer taylorstep.

(* q^n in Q (archimedean.v shadows Qmult) *)
Definition Qpow (q : Q) (n : nat) : Q := Nat.iter n (QArith_base.Qmult q) 1%Q.

Section Step.
Variable w : Z.
#[local] Instance step_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance step_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance step_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.

(* the weight 2^k as an exact ball *)
Definition bpow2 (k : nat) : ball := B (Z.shiftl 1 (w + Z.of_nat k)) 0.

(* the weight exponent of a step from y: 2^k is about the largest |y_i|, and at least 1 *)
Definition weight_exp {d} (y : ball^(S d)) : nat :=
  Z.to_nat (Z.log2 (fold_right (fun i a => Z.max a (Z.abs (m (tuple_nth i y bzero)) + e (tuple_nth i y bzero)))
                       0%Z (seq 0 (S d))) - w).

(* an upper bound for the rate Rb = 4 M 2^-k of odederivative.v, with weight 2^k *)
Definition radius {d} (k : nat) (p : (@mpoly ball (S d))^(S d)) (y : ball^(S d)) : Q :=
  (4 * sup w (poly_M (bpow2 k) p y) * Qmake 1 (two_pow k))%Q.

(* one step of size h = 2^-s and order N, from the derivative polynomials Fis (highest
   order first, as taylor_lists computes them, of order >= N).  With q >= h Rb and
   q <= 1/4, h is in the domain |h| <= 1/(4 Rb) of the step and the Taylor polynomial is
   within 2^k 2 q^(N+1) of it (taylor_error); one more ulp covers the rounding. *)
Definition step {d} (p : (@mpoly ball (S d))^(S d)) (Fis : (list (@mpoly ball (S d)))^(S d))
  (N : nat) (s : Z) (y : ball^(S d)) : option (ball^(S d)) :=
  let k := weight_exp y in
  let q := (radius k p y * (Qmake 1 (Z.to_pos (Z.shiftl 1 s))))%Q in
  if (Qle_bool q (Qmake 1 4) && Z.leb 0 s && Z.leb s w)%bool then
    let h := B (Z.shiftl 1 (w - s)%Z) 0 in
    let err := (ulps w (Qpow 2 k * (2 * Qpow q (S N))) + 1)%Z in
    Some (proj1_sig (seq_to_tuple (def := bzero) (fun i =>
      let l := tuple_nth i Fis [] in
      let y' := taylor_value (skipn (length l - S N)%nat l) y h in
      B (m y') (e y' + err)%Z) (S d)))
  else None.

Fixpoint run {d} p Fis N (ss : list Z) (y : ball^(S d)) : option (ball^(S d)) :=
  match ss with [] => Some y | s :: ss' =>
    match step p Fis N s y with Some y' => run p Fis N ss' y' | None => None end end.

(* the weight exponent of step j of the run along ss from y *)
Definition run_weight {d} p Fis N ss (y : ball^(S d)) j : nat :=
  match run p Fis N (firstn j ss) y with Some b => weight_exp b | None => O end.

(* the step together with the equation for its result, for matching in real_run *)
Definition step_eq {d} p Fis N s (y : ball^(S d)) : {r | step p Fis N s y = r} := exist _ _ eq_refl.
Arguments step_eq : simpl never.
End Step.

Lemma Forall2_skipn {X Y} (R : X -> Y -> Prop) l l' k : Forall2 R l l' -> Forall2 R (skipn k l) (skipn k l').
Proof. intros F. revert k. induction F; intros [|k]; simpl; auto. Qed.

Section BallStep.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := A)).
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.

#[local] Instance ball_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance ball_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance ball_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.

Let I := inb w.
Let I0 : I 0 0 := inb_zero w.
Let I1 : I 1 1 := inb_one w w0.
Let Iadd : forall a b a' b', I a b -> I a' b' -> I (a + a') (b + b') := fun a b a' b' => inb_add w a a' b b'.
Let Imul : forall a b a' b', I a b -> I a' b' -> I (a * a') (b * b') := fun a b a' b' => inb_mul w w0 a a' b b'.

Local Abbreviation P := (Z.to_pos (Z.shiftl 1 w)).

Lemma inb_proper x x' b : x == x' -> I x b -> I x' b.
Proof. intros E [Eb N]. split; auto. unfold near in *. rewrite <- E. auto. Qed.

(* a point close to a point of b lies in b enlarged by the distance *)
Lemma inb_close x x' b r : I x b -> abs (x' - x) <= inject_Q (Qmake r P) -> (0 <= r)%Z -> I x' (B (m b) (e b + r)).
Proof.
  intros [Eb N] D Hr. split; [simpl; lia|]. unfold near in *. cbn [m e].
  setoid_replace (x' - inject_Q (Qmake (m b) P)) with ((x' - x) + (x - inject_Q (Qmake (m b) P))) by ring.
  apply (le_trans _ _ _ (abs_triangle _ _)).
  apply (le_trans _ _ _ (le_le_plus_le _ _ _ _ D N)). rewrite <- Qplus. apply Qle.
  unfold QArith_base.Qle, QArith_base.Qplus. simpl. nia.
Qed.

Lemma inject_Q_nonneg q : QArith_base.Qle 0 q -> 0 <= inject_Q q.
Proof. intros L. rewrite <- Q0. apply Qle; auto. Qed.

Lemma npow_inject_Q q n : npow (inject_Q q) n == inject_Q (Qpow q n).
Proof. induction n; simpl; [rewrite Q1; reflexivity|]. rewrite Qmult, IHn. reflexivity. Qed.

Lemma Qpow_nonneg q n : QArith_base.Qle 0 q -> QArith_base.Qle 0 (Qpow q n).
Proof.
  intros L. induction n; simpl; [unfold QArith_base.Qle; simpl; lia|].
  apply Qmult_le_0_compat; auto.
Qed.

Lemma Qpow_half n : Qeq (Qpow (Qmake 1 2) n) (Qmake 1 (Z.to_pos (2 ^ Z.of_nat n))).
Proof.
  induction n; [reflexivity|]. simpl Qpow. rewrite IHn. unfold Qeq. cbn [Qnum Qden QArith_base.Qmult].
  assert (0 < 2 ^ Z.of_nat n)%Z by (apply Z.pow_pos_nonneg; lia).
  rewrite Pos2Z.inj_mul, !Z2Pos.id; [|apply Z.pow_pos_nonneg; lia|auto].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia.
  - apply Z.pow_pos_nonneg; lia.
Qed.

Lemma inv2_pow_le n : (Z.to_nat w <= n)%nat -> npow inv2 n <= inject_Q (Qmake 1 P).
Proof.
  intros L. unfold inv2. simpl inv_Sn. rewrite npow_inject_Q, Qpow_half. apply Qle.
  assert (0 < 2 ^ Z.of_nat n)%Z by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
  unfold QArith_base.Qle. cbn [Qnum Qden]. rewrite Z.shiftl_1_l, !Z2Pos.id by auto.
  assert (2 ^ w <= 2 ^ Z.of_nat n)%Z by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma ulps_spec q : QArith_base.Qle q (Qmake (ulps w q) P).
Proof.
  destruct (P_spec w w0) as [Hp Hp0]. unfold ulps.
  pose proof (Qle_ceiling (q * inject_Z (Z.shiftl 1 w))) as C.
  set (c := Qceiling _) in *. destruct q as [a b].
  unfold QArith_base.Qle, QArith_base.Qmult, inject_Z in *. simpl in *. rewrite Hp. nia.
Qed.

Lemma one_le_mul a b : 1 <= a -> 1 <= b -> 1 <= a * b.
Proof.
  intros Ha Hb. apply le_iff_le0 in Ha, Hb. apply le_iff_le0.
  setoid_replace (a * b - 1) with ((a - 1) * (b - 1) + (a - 1) + (b - 1)) by ring.
  setoid_replace (0 : A) with (0 + 0 + 0 : A) by ring.
  apply le_le_plus_le; [apply le_le_plus_le|]; auto. apply mul_pos_pos; auto.
Qed.


(* multiplication by an exact nonnegative ball *)
Lemma upb_mul_exact x y a b : x == inject_Q (Qmake (m a) P) -> e a = 0%Z -> (0 <= m a)%Z ->
  upb w y b -> upb w (x * y) (bmul w a b).
Proof.
  intros Ex Ea Ma U. unfold upb in *. rewrite Ex.
  apply (le_trans _ (inject_Q (Qmake (m a) P) * inject_Q (Qmake (m b + e b) P))).
  { apply mul_le_compat_pos; [|exact U]. rewrite <- Q0. apply Qle. unfold QArith_base.Qle. simpl. lia. }
  rewrite <- Qmult. apply Qle.
  destruct (P_spec w w0) as [Hp Hp0].
  pose proof (shr_spec w w0 (m a * m b)) as [S1 S2].
  pose proof (shr_up_spec w w0 (Z.abs (m a) * e b + Z.abs (m b) * e a + e a * e b)) as U'.
  cbn [bmul m e]. rewrite Ea in *.
  set (sh := shr w (m a * m b)) in *. set (u := shr_up w _) in *. set (pp := Z.shiftl 1 w) in *.
  rewrite Z.abs_eq in U' by exact Ma.
  unfold QArith_base.Qle, QArith_base.Qmult. cbn [Qnum Qden]. rewrite Pos2Z.inj_mul, Hp. nia.
Qed.

Lemma poly_norm_w_upb n rho rhob (p : @mpoly A n) pb : rho == inject_Q (Qmake (m rhob) P) -> e rhob = 0%Z -> (0 <= m rhob)%Z ->
  mrel I n p pb -> upb w (poly_norm_w rho p) (poly_norm_w rhob pb).
Proof.
  intros Er Ee Em. revert p pb. induction n; intros p pb Hp.
  - apply upb_abs; auto.
  - induction Hp; [apply upb_zero|].
    change (upb w (poly_norm_w rho x + rho * poly_norm_w rho (l : @mpoly A (S n)))
              (badd (poly_norm_w rhob y) (bmul w rhob (poly_norm_w rhob (l' : @mpoly ball (S n)))))).
    apply upb_add; auto. apply upb_mul_exact; auto.
Qed.

Lemma poly_vec_bound_w_upb d n rho rhob (p : (@mpoly A (S d))^n) pb : rho == inject_Q (Qmake (m rhob) P) -> e rhob = 0%Z -> (0 <= m rhob)%Z ->
  trel (mrel I (S d)) p pb -> upb w (poly_vec_bound_w rho p) (poly_vec_bound_w rhob pb).
Proof.
  intros Er Ee Em. revert p pb. induction n; intros p pb Hp; [apply upb_zero|].
  destruct (destruct_tuple_cons p) as [p0 [pt ->]]. destruct (destruct_tuple_cons pb) as [q0 [qt ->]].
  rewrite !poly_vec_bound_w_cons. apply upb_max; auto.
  - apply poly_norm_w_upb; auto. specialize (Hp 0%nat ltac:(lia) 0 0). rewrite !tuple_nth_cons_hd in Hp. exact Hp.
  - apply IHn. intros i Hi a b. specialize (Hp (S i) ltac:(lia) a b). rewrite !tuple_nth_cons_tl in Hp. exact Hp.
Qed.

Lemma Qpow2 k : Qeq (Qpow 2 k) (inject_Z (2 ^ Z.of_nat k)).
Proof.
  induction k; [reflexivity|]. change (Qpow 2 (S k)) with (2 * Qpow 2 k)%Q. rewrite IHk.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite inject_Z_mult. reflexivity.
Qed.

Lemma bpow2_spec k : npow (embNat 2 : A) k == inject_Q (Qmake (m (bpow2 w k)) P).
Proof.
  destruct (P_spec w w0) as [Hp Hp0].
  change (npow (embNat 2 : A) k) with (npow (inject_Q 2 : A) k). rewrite npow_inject_Q.
  apply injectQ_proper. rewrite Qpow2. unfold bpow2. cbn [m].
  change (Qeq (inject_Z (2 ^ Z.of_nat k)) (Qmake (Z.shiftl 1 (w + Z.of_nat k)) P)).
  unfold Qeq. cbn [Qnum Qden inject_Z].
  rewrite Hp, !Z.shiftl_1_l, Z.pow_add_r by lia. ring.
Qed.

Lemma poly_M_upb d k (p : (@mpoly A (S d))^(S d)) pb y yb :
  trel (mrel I (S d)) p pb -> trel I y yb -> upb w (poly_M (npow (embNat 2) k) p y) (poly_M (bpow2 w k) pb yb).
Proof.
  intros Hp Hy. pose proof (bpow2_spec k) as Er.
  assert (Em : (0 <= m (bpow2 w k))%Z) by (unfold bpow2; cbn [m]; rewrite Z.shiftl_1_l; apply Z.pow_nonneg; lia).
  unfold poly_M. apply upb_max.
  - unfold upb. rewrite Er. apply Qle. unfold QArith_base.Qle. simpl. lia.
  - apply poly_vec_bound_w_upb; auto. apply (shift_mpoly_rel I I0 I1 Iadd Imul); auto.
Qed.



(* the step on balls encloses the exact step: if the balls pb, Fb, yb enclose the
   right-hand side p, its derivative polynomials up to order Nmax and the value y, then
   h = 2^-s is in the domain of sol_value and the result encloses y_i + sol_value at h *)
Lemma step_sound d (p : (@mpoly A (S d))^(S d)) pb Fb Nmax N s (y : A^(S d)) yb yb' :
  trel (mrel I (S d)) p pb ->
  (forall i, (i < S d)%nat -> Forall2 (mrel I (S d)) (taylor_list (poly_lie_deriv p) (poly_comp1 i) Nmax) (tuple_nth i Fb [])) ->
  (N <= Nmax)%nat -> trel I y yb -> step w pb Fb N s yb = Some yb' ->
  let h := inject_Q (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) in
  let k := weight_exp w yb in
  abs h <= rad d p y k /\
  forall Hh i, (i < S d)%nat -> I ((sol_value d p y k h Hh) \_ i + y\_i) (tuple_nth i yb' bzero).
Proof.
  intros Hp HF HN Hy Hs h k. unfold step in Hs. fold k in Hs.
  set (q := (radius w k pb yb * Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q) in Hs.
  destruct (Qle_bool q (Qmake 1 4) && Z.leb 0 s && Z.leb s w)%bool eqn:C; [|discriminate].
  apply andb_prop in C as [C Cw]. apply andb_prop in C as [Cq Cs].
  apply Qle_bool_imp_le in Cq. apply Z.leb_le in Cs, Cw.
  destruct (seq_to_tuple _ _) as [t Ht] in Hs. injection Hs as <-.
  assert (UM : Mw d p y k <= inject_Q (sup w (poly_M (bpow2 w k) pb yb))) by (apply upb_sup; apply poly_M_upb; auto).
  set (hq := Qmake 1 (Z.to_pos (Z.shiftl 1 s))) in *.
  assert (Ah : abs h == inject_Q hq) by (unfold h; rewrite abs_inject_Q; reflexivity).
  set (rk := Qmake 1 (two_pow k)).
  assert (Erk : npow (inv2 : A) k == inject_Q rk) by apply npow_inv2.
  (* q bounds |h| Rb *)
  assert (Er : inject_Q q == inject_Q 4 * inject_Q (sup w (poly_M (bpow2 w k) pb yb)) * inject_Q rk * inject_Q hq).
  { unfold q, radius. rewrite <- !Qmult. reflexivity. }
  assert (Hq : abs h * Rb d p y k <= inject_Q q).
  { rewrite Ah, Er. unfold Rb. rewrite Erk.
    setoid_replace (inject_Q hq * (inject_Q 4 * Mw d p y k * inject_Q rk)) with ((inject_Q hq * inject_Q 4 * inject_Q rk) * Mw d p y k) by ring.
    setoid_replace (inject_Q 4 * inject_Q (sup w (poly_M (bpow2 w k) pb yb)) * inject_Q rk * inject_Q hq) with
      ((inject_Q hq * inject_Q 4 * inject_Q rk) * inject_Q (sup w (poly_M (bpow2 w k) pb yb))) by ring.
    apply mul_le_compat_pos; auto. rewrite <- !Qmult. apply inject_Q_nonneg.
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; unfold QArith_base.Qle; simpl; lia. }
  assert (Hq4 : inject_Q q <= inject_Q (Qmake 1 4)) by (apply Qle; auto).
  assert (q0 : 0 <= abs h * Rb d p y k)
    by (apply mul_pos_pos; [apply abs_nonneg|apply (le_trans _ _ _ (Rc_nonneg d p y k) (Rc_le_Rb d p y k))]).
  assert (Hq2 : (1 + 1) * inject_Q q <= (1 : A)).
  { rewrite <- Q1, <- Qplus, <- Qmult. apply Qle. apply (Qle_trans _ (2 * Qmake 1 4)); [|unfold QArith_base.Qle; simpl; lia].
    apply Qmult_le_l; auto. reflexivity. }
  (* h is in the domain of the step: |h| = |h| (4 Rb rad) <= 4 q rad <= rad *)
  assert (Hh : abs h <= rad d p y k).
  { pose proof (rad_spec d p y k) as E. pose proof (rad_nonneg d p y k) as R0.
    assert (E' : abs h == inject_Q 4 * (abs h * Rb d p y k) * rad d p y k).
    { setoid_replace (inject_Q 4 * (abs h * Rb d p y k) * rad d p y k) with (abs h * (inject_Q 4 * Rb d p y k * rad d p y k)) by ring.
      rewrite E. ring. }
    rewrite E' at 1.
    apply (le_trans _ (inject_Q 4 * inject_Q (Qmake 1 4) * rad d p y k)).
    - rewrite !(mulC _ (rad d p y k)). apply mul_le_compat_pos; auto.
      apply mul_le_compat_pos; [apply inject_Q_nonneg; unfold QArith_base.Qle; simpl; lia|]. apply (le_trans _ _ _ Hq Hq4).
    - rewrite <- Qmult. setoid_replace (inject_Q (4 * Qmake 1 4) : A) with (1 : A) by (rewrite <- Q1; apply injectQ_proper; reflexivity).
      rewrite mulC, mul1. apply le_refl. }
  split; auto. intros Hh0 i Hi.
  rewrite Ht by auto. set (L := tuple_nth i Fb []) in *.
  assert (LL : length L = S Nmax)
    by (pose proof (Forall2_length (HF i Hi)) as E; rewrite taylor_list_length in E; unfold L; lia).
  rewrite LL. replace (S Nmax - S N)%nat with (Nmax - N)%nat by lia.
  (* the step size is exact on balls *)
  set (hb := {| m := Z.shiftl 1 (w - s); e := 0 |}).
  assert (Ih : I h hb).
  { split; [simpl; lia|]. apply near_inject_Q. unfold hb. cbn [m e].
    assert (Eq : Qeq (Qmake (Z.shiftl 1 (w - s)) (Z.to_pos (Z.shiftl 1 w))) hq).
    { unfold hq, Qeq. cbn [Qnum Qden]. rewrite !Z.shiftl_1_l.
      assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia).
      assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
      rewrite !Z2Pos.id by lia. rewrite <- Z.pow_add_r by lia. replace (w - s + s)%Z with w by lia. ring. }
    rewrite Eq. unfold Qminus. rewrite Qplus_opp_r. unfold QArith_base.Qle. simpl. lia. }
  (* the Taylor polynomial of order N on balls encloses the real one *)
  assert (E1 : I (taylor_value (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y h) (taylor_value (skipn (Nmax - N) L) yb hb)).
  { unfold taylor_value. apply (eval_poly_rel I I0 Iadd Imul); auto.
    rewrite <- (taylor_list_skipn (poly_lie_deriv p) (poly_comp1 i) Nmax N HN).
    eapply (taylor_coeffs_rel I I0 I1 Iadd Imul); [intros q1 _; apply (inb_of_Q w w0 q1)| |auto].
    apply Forall2_skipn, HF; auto. }
  (* the truncation error: 2^k 2 q^(N+1) (taylor_error) *)
  set (err := (Qpow 2 k * (2 * Qpow q (S N)))%Q).
  assert (Q0' : QArith_base.Qle 0 err).
  { apply Qmult_le_0_compat; [apply Qpow_nonneg; unfold QArith_base.Qle; simpl; lia|].
    apply Qmult_le_0_compat; [unfold QArith_base.Qle; simpl; lia|apply Qpow_nonneg].
    unfold q. apply Qmult_le_0_compat; [|unfold hq, QArith_base.Qle; simpl; lia].
    unfold radius, sup. apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; unfold QArith_base.Qle; simpl; try lia. }
  apply (inb_close _ _ _ _ E1).
  2:{ pose proof (ulps_spec err) as U. pose proof (Qle_trans _ _ _ Q0' U) as V. unfold QArith_base.Qle in V. cbn [Qnum Qden] in V. lia. }
  pose proof (taylor_error d p y i k Hi h Hh0 N (inject_Q q) Hq Hq2) as T.
  apply (le_trans _ _ _ T). pose proof (ulps_spec err) as U.
  apply (le_trans _ (inject_Q err)).
  - assert (T2 : (#2 : A) == inject_Q 2) by (rewrite embNatQ; reflexivity).
    assert (K2 : forall n, npow (#2 : A) n == npow (inject_Q 2) n)
      by (induction n; cbn [npow]; [reflexivity|rewrite IHn, T2; reflexivity]).
    unfold err. rewrite !Qmult, <- (npow_inject_Q q (S N)), <- (npow_inject_Q 2 k), <- K2.
    unfold Kb. set (P2 := npow (#2 : A) k). set (X := npow (inject_Q q : A) (S N)).
    assert (two : inject_Q 2 == (1 + 1 : A)) by (rewrite <- Q1, <- Qplus; reflexivity).
    rewrite two. apply le_iff_le0.
    setoid_replace (P2 * ((1 + 1) * X) - (1 + 1) * P2 * X) with (0 : A) by ring. apply le_refl.
  - apply (le_trans _ (inject_Q (Qmake (ulps w err) P))); [apply Qle; auto|].
    apply Qle. unfold QArith_base.Qle. simpl. lia.
Qed.
End BallStep.

Section Run.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Variables (d : nat) (p : (@mpoly A (S d))^(S d)) (Nmax : nat).

(* pb and Fb enclose p and its derivative polynomials up to order Nmax at precision w *)
Definition encl w (pb : (@mpoly ball (S d))^(S d)) (Fb : (list (@mpoly ball (S d)))^(S d)) :=
  trel (mrel (inb w) (S d)) p pb /\
  forall i, (i < S d)%nat -> Forall2 (mrel (inb w) (S d)) (taylor_list (poly_lie_deriv p) (poly_comp1 i) Nmax) (tuple_nth i Fb []).

Definition hstep (s : Z) : A := inject_Q (Qmake 1 (Z.to_pos (Z.shiftl 1 s))).

(* the exact solution after a step of size 2^-s, given that 2^-s is in its domain *)
Definition next k (y : A^(S d)) s (Hh : abs (hstep s) <= rad d p y k) : A^(S d) :=
  proj1_sig (seq_to_tuple (def := 0) (fun i => (sol_value d p y k (hstep s) Hh) \_ i + y\_i) (S d)).

Lemma next_encl w k y s Hh (yb : ball^(S d)) :
  (forall Hh' i, (i < S d)%nat -> inb w ((sol_value d p y k (hstep s) Hh') \_ i + y\_i) (tuple_nth i yb bzero)) ->
  trel (inb w) (next k y s Hh) yb.
Proof.
  intros F i Hi a b. unfold next. destruct (seq_to_tuple _ _) as [t Ht]. cbn [proj1_sig].
  rewrite (tuple_nth_indep t i a 0), (tuple_nth_indep yb i b bzero), Ht by auto. apply F; auto.
Qed.

Variables (wc : Z) (Hwc : (0 <= wc)%Z) (pc : (@mpoly ball (S d))^(S d)) (Fc : (list (@mpoly ball (S d)))^(S d)).
Variables (Nc : nat) (HNc : (Nc <= Nmax)%nat).
Hypothesis Hc : encl wc pc Fc.

(* the exact trajectory along the step sizes 2^-s, s in ss; the domain
   conditions come from the steps on balls at precision wc (which must succeed) *)
Fixpoint real_run (ss : list Z) (y : A^(S d)) (yb : ball^(S d)) (Hy : trel (inb wc) y yb) {struct ss} : A^(S d) :=
  match ss with
  | [] => y
  | s :: ss' =>
    match step_eq wc pc Fc Nc s yb with
    | exist _ (Some yb') E =>
      let S := step_sound wc Hwc d p pc Fc Nmax Nc s y yb yb' (proj1 Hc) (proj2 Hc) HNc Hy E in
      real_run ss' (next (weight_exp wc yb) y s (proj1 S)) yb' (next_encl wc _ y s (proj1 S) yb' (proj2 S))
    | exist _ None _ => y
    end
  end.

(* runs on balls at any precision w enclose the exact trajectory *)
Lemma run_sound w (Hw : (0 <= w)%Z) pb Fb N (HN : (N <= Nmax)%nat) (He : encl w pb Fb) :
  forall ss y yb Hy yw r, trel (inb w) y yw -> run wc pc Fc Nc ss yb <> None ->
  run w pb Fb N ss yw = Some r -> trel (inb w) (real_run ss y yb Hy) r.
Proof.
  induction ss as [|s ss IH]; intros y yb Hy yw r Hyw Hr Hrun.
  - simpl in Hrun. injection Hrun as <-. auto.
  - cbn [real_run]. cbn [run] in Hr, Hrun.
    destruct (step_eq wc pc Fc Nc s yb) as [[yb'|] E]; rewrite E in Hr; [|contradiction].
    cbv beta iota zeta.
    destruct (step w pb Fb N s yw) as [yw'|] eqn:E'; [|discriminate].
    apply (IH _ _ _ yw'); auto.
    apply next_encl. intros Hh' i Hi.
    destruct (step_sound w Hw d p pb Fb Nmax N s y yw yw' (proj1 He) (proj2 He) HN Hyw E') as [Hw1 Hw2].
    set (k1 := weight_exp wc yb) in *. set (k2 := weight_exp w yw) in *.
    assert (Ew : (sol_value d p y k2 (hstep s) Hw1) \_ i + y\_i == (sol_value d p y k1 (hstep s) Hh') \_ i + y\_i)
      by (apply ring_eq_plus_eq; [apply (tuple_nth_proper i _ _ (sol_value_weight d p y k2 k1 (hstep s) Hw1 Hh') 0 0 (reflexivity _))|reflexivity]).
    exact (inb_proper w _ _ _ Ew (Hw2 Hw1 i Hi)).
Qed.

(* the run along ss, cut after j + 1 steps, is one step after the run cut after j steps *)
Lemma real_run_prefix ss : forall y yb Hy j, (j < length ss)%nat -> run wc pc Fc Nc ss yb <> None ->
  exists Hh, real_run (firstn (S j) ss) y yb Hy
    = next (run_weight wc pc Fc Nc ss yb j) (real_run (firstn j ss) y yb Hy) (nth j ss 0%Z) Hh.
Proof.
  induction ss as [|s ss IH]; intros y yb Hy j J Hrun; [simpl in J; lia|]. cbn [run] in Hrun.
  destruct j as [|j]; cbn [firstn nth real_run];
    destruct (step_eq wc pc Fc Nc s yb) as [[yb'|] E]; rewrite E in Hrun; try contradiction.
  - eexists. reflexivity.
  - assert (W : run_weight wc pc Fc Nc (s :: ss) yb (S j) = run_weight wc pc Fc Nc ss yb' j)
      by (unfold run_weight; cbn [firstn run]; rewrite E; reflexivity).
    rewrite W. apply IH; auto. simpl in J. lia.
Qed.
End Run.
