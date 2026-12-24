(* Steps and runs on balls over a normed algebra E (ball.v), and their soundness:
   a ball step encloses the exact step, the value of the solution (sol of polystep.v),
   when the balls of the right-hand side, the derivative polynomials and the initial
   value enclose the exact ones (step_sound); a ball run encloses the exact trajectory
   exact_run (run_sound).  Norm bounds, the weight and the step size are real balls. *)
From Stdlib Require Import Psatz List ZArith QArith Qabs Qminmax Qround.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers formalsolution polynomial polyivp transfer.
Require Import normedspace polystep ball.
Import ListNotations.

(* q^n in Q (archimedean.v shadows Qmult) *)
Section Step.
Context {Bt : Type} `{BO : BallOps Bt}.
Variable w : Z.
#[local] Instance step_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance step_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance step_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Existing Instance bt_setoid.
#[local] Instance step_bt_ring : @RawRing Bt bt_setoid := bt_rawRing w.

(* the weight 2^k as an exact ball *)
Definition bpow2 (k : nat) : ball := B (Z.shiftl 1 (w + Z.of_nat k)) 0.

(* the weight exponent of a step from y: 2^k is about the largest norm of the y_i, and at least 1 *)
Definition weight_exp {d} (y : Bt^(S d)) : nat :=
  Z.to_nat (Z.log2 (fold_right (fun i a => let nb := bt_norm w (tuple_nth i y (bt_zero w)) in
                                  Z.max a (Z.abs (m nb) + e nb))
                       0%Z (seq 0 (S d))) - w).

(* an upper bound for the rate Rb = 4 M 2^-k of polystep.v, with weight 2^k *)
Definition radius {d} (k : nat) (p : (@mpoly Bt (S d))^(S d)) (y : Bt^(S d)) : Q :=
  (4 * sup w (poly_M_with (bt_norm w) (bpow2 k) p y) * Qmake 1 (two_pow k))%Q.

(* the truncation error bound of a step of size 2^-s and order N, with weight exponent k and
   rate r *)
Definition trunc N k r s : Q := qpow 2 k * (2 * qpow (r * Qmake 1 (Z.to_pos (Z.shiftl 1 s))) (S N)).

(* one step of size h = 2^-s and order N, from the derivative polynomials Fis (highest
   order first, as taylor_lists computes them, of order >= N, the k-th one divided by k!).  With q >= h Rb and
   q <= 1/4, h is in the domain |h| <= 1/(4 Rb) of the step and the Taylor polynomial,
   evaluated by Horner with the action of the real ball h, is within 2^k 2 q^(N+1) of
   it (taylor_error_on); one more ulp covers the rounding. *)
Definition step_at {d} (r tr : Q) (Fis : (list (@mpoly Bt (S d)))^(S d))
  (N : nat) (s : Z) (y : Bt^(S d)) : option (Bt^(S d)) :=
  let q := (r * (Qmake 1 (Z.to_pos (Z.shiftl 1 s))))%Q in
  if (Qle_bool q (Qmake 1 4) && Z.leb 0 s && Z.leb s w)%bool then
    let h := B (Z.shiftl 1 (w - s)%Z) 0 in
    let err := (ulps w tr + 1)%Z in
    Some (proj1_sig (seq_to_tuple (def := bt_zero w) (fun i =>
      let l := tuple_nth i Fis [] in
      bt_widen w (taylor_value_with (bt_act w) (fun _ c => c) (skipn (length l - S N) l) y h) err) (S d)))
  else None.

(* step_at with the rate r of y and the truncation error bound; the solver computes them once per step *)
Definition step {d} (p : (@mpoly Bt (S d))^(S d)) Fis N s (y : Bt^(S d)) : option (Bt^(S d)) :=
  let k := weight_exp y in let r := radius k p y in step_at r (trunc N k r s) Fis N s y.

Lemma step_exp_range {d} p Fis N s (y y' : Bt^(S d)) : step p Fis N s y = Some y' -> (0 <= s <= w)%Z.
Proof.
  unfold step, step_at. cbv zeta. destruct andb eqn:C; [|discriminate]. intros _.
  rewrite !andb_true_iff, !Z.leb_le in C. lia.
Qed.

(* the steps of l, each given by its order N and the exponent s of its size 2^-s *)
Fixpoint run {d} p Fis (l : list (nat * Z)) (y : Bt^(S d)) : option (Bt^(S d)) :=
  match l with [] => Some y | (N, s) :: l' =>
    match step p Fis N s y with Some y' => run p Fis l' y' | None => None end end.

(* the weight exponent of step j of the run along l from y *)
Definition run_weight {d} p Fis l (y : Bt^(S d)) j : nat :=
  match run p Fis (firstn j l) y with Some b => weight_exp b | None => O end.
End Step.

Lemma Forall2_skipn {X Y} (R : X -> Y -> Prop) l l' k : Forall2 R l l' -> Forall2 R (skipn k l) (skipn k l').
Proof. intros F. revert k. induction F; intros [|k]; simpl; auto. Qed.

(* the derivative polynomials of the component i, the k-th one divided by k! *)
Section ScaledList.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring SRing: (ComRingTheory (A := CRcarrier CR)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Definition scaled_list {d} (p : (@mpoly E (S d))^(S d)) i n : list (@mpoly E (S d)) :=
  scale_list (fun k c => vscale ![k] c) (taylor_list (poly_lie_deriv p) (poly_comp1 i) n).

Lemma scaled_value {d} (p : (@mpoly E (S d))^(S d)) i n y (h : CRcarrier CR) :
  taylor_value_with vscale (fun _ c => c) (scaled_list p i n) y h
    == taylor_value_with vscale (fun k c => vscale ![k] c) (taylor_list (poly_lie_deriv p) (poly_comp1 i) n) y h.
Proof.
  apply taylor_value_scale_list.
  - intros k a b E'. apply vscale_proper; [reflexivity|exact E'].
  - intros k. assert (Z0 : (0 : E) == vscale 0 0) by (rewrite vscale_zero; apply alg_zero).
    transitivity (vscale (![k] * 0) (0 : E)); [rewrite vscale_mul; apply vscale_proper; [reflexivity|exact Z0]|].
    rewrite Z0 at 2. apply vscale_proper; [ring|reflexivity].
  - intros k a b. rewrite !alg_add. apply vscale_addr.
  - intros k a b. symmetry. apply mul_vscale_r.
  - intros a b E'. apply vscale_proper; [reflexivity|exact E'].
Qed.
End ScaledList.

Section BallStep.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := A)).
Local Notation "`| x |" := (norm x) (at level 0, x at level 99).
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.

#[local] Instance ball_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance ball_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance ball_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Existing Instance bt_setoid.
#[local] Instance bt_ring : @RawRing Bt bt_setoid := bt_rawRing w.

Let I := inbE w.
Let I0 : I 0 0 := inbE_zero w w0.
Let I1 : I 1 1 := inbE_one w w0.
Let Iadd : forall a b a' b', I a b -> I a' b' -> I (a + a') (b + b') := fun a b a' b' => inbE_add w a a' b b' w0.
Let Imul : forall a b a' b', I a b -> I a' b' -> I (a * a') (b * b') := fun a b a' b' => inbE_mul w a a' b b' w0.

Local Abbreviation P := (Z.to_pos (Z.shiftl 1 w)).

Lemma ulps_spec q : QArith_base.Qle q (Qmake (ulps w q) P).
Proof.
  destruct (P_spec w w0) as [Hp Hp0]. unfold ulps.
  pose proof (Qle_ceiling (q * inject_Z (Z.shiftl 1 w))) as C.
  set (c := Qceiling _) in *. destruct q as [a b].
  unfold QArith_base.Qle, QArith_base.Qmult, inject_Z in *. simpl in *. rewrite Hp. nia.
Qed.

(* multiplication by an exact nonnegative ball *)
Lemma upb_mul_exact (x y : A) a b : x == inject_Q (Qmake (m a) P) -> e a = 0%Z -> (0 <= m a)%Z ->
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

Lemma qpow2 k : Qeq (qpow 2 k) (inject_Z (2 ^ Z.of_nat k)).
Proof.
  induction k; [reflexivity|]. change (qpow 2 (S k)) with (2 * qpow 2 k)%Q. rewrite IHk.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite inject_Z_mult. reflexivity.
Qed.

Lemma bpow2_spec k : inject_Q (qpow 2 k) == (inject_Q (Qmake (m (bpow2 w k)) P) : A).
Proof.
  destruct (P_spec w w0) as [Hp Hp0].
  apply injectQ_proper. rewrite qpow2. unfold bpow2. cbn [m].
  change (Qeq (inject_Z (2 ^ Z.of_nat k)) (Qmake (Z.shiftl 1 (w + Z.of_nat k)) P)).
  unfold Qeq. cbn [Qnum Qden inject_Z].
  rewrite Hp, !Z.shiftl_1_l, Z.pow_add_r by lia. ring.
Qed.

Lemma poly_M_upb d k (p : (@mpoly E (S d))^(S d)) pb y yb :
  trel (mrel I (S d)) p pb -> trel I y yb ->
  upb w (poly_M_with norm (inject_Q (qpow 2 k)) p y) (poly_M_with (bt_norm w) (bpow2 w k) pb yb).
Proof.
  intros Hp Hy. pose proof (bpow2_spec k) as Er.
  assert (Em : (0 <= m (bpow2 w k))%Z) by (unfold bpow2; cbn [m]; rewrite Z.shiftl_1_l; apply Z.pow_nonneg; lia).
  unfold poly_M_with. apply upb_max.
  - unfold upb. rewrite Er. apply Qle. unfold QArith_base.Qle. simpl. lia.
  - apply (poly_vec_bound_with_rel I (upb w) norm (bt_norm w)).
    + intros x b. apply inbE_norm, w0.
    + apply upb_zero.
    + intros. apply upb_add; auto.
    + intros a b U. apply upb_mul_exact; auto.
    + intros. apply upb_max; auto.
    + apply (shift_mpoly_rel I I0 I1 Iadd Imul); auto.
Qed.

(* the step on balls encloses the exact step: if the balls pb, Fb, yb enclose the
   right-hand side p, its derivative polynomials up to order Nmax and the value y, then
   h = 2^-s is in the domain of the solution and the result encloses y_i + sol at h *)
Lemma step_sound d (p : (@mpoly E (S d))^(S d)) pb Fb Nmax N s (y : E^(S d)) yb yb' :
  trel (mrel I (S d)) p pb ->
  (forall i, (i < S d)%nat -> Forall2 (mrel I (S d)) (scaled_list p i Nmax) (tuple_nth i Fb [])) ->
  (N <= Nmax)%nat -> trel I y yb -> step w pb Fb N s yb = Some yb' ->
  let h := (inject_Q (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) : A) in
  let k := weight_exp w yb in
  abs h <= rad d p y (qpow 2 k) /\
  forall i, (i < S d)%nat -> I ((sol d p y (qpow 2 k) h) \_ i + y\_i) (tuple_nth i yb' (bt_zero w)).
Proof.
  intros Hp HF HN Hy Hs h k. unfold step, step_at, trunc in Hs. fold k in Hs.
  set (q := (radius w k pb yb * Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q) in Hs.
  destruct (Qle_bool q (Qmake 1 4) && Z.leb 0 s && Z.leb s w)%bool eqn:C; [|discriminate].
  apply andb_prop in C as [C Cw]. apply andb_prop in C as [Cq Cs].
  apply Qle_bool_imp_le in Cq. apply Z.leb_le in Cs, Cw.
  destruct (seq_to_tuple _ _) as [t Ht] in Hs. injection Hs as <-.
  assert (UM : Mw d p y (qpow 2 k) <= inject_Q (sup w (poly_M_with (bt_norm w) (bpow2 w k) pb yb)))
    by (rewrite (Mw_poly_M_with d p y (qpow 2 k)); apply upb_sup; apply poly_M_upb; auto).
  set (hq := Qmake 1 (Z.to_pos (Z.shiftl 1 s))) in *.
  assert (Ah : abs h == inject_Q hq) by (unfold h; rewrite abs_inject_Q; reflexivity).
  set (rk := Qmake 1 (two_pow k)).
  assert (Erk : inject_Q (/ qpow 2 k) == (inject_Q rk : A)).
  { apply injectQ_proper. unfold rk. rewrite qpow2.
    assert (Zk : forall n, (2 ^ Z.of_nat n)%Z = Z.pos (two_pow n)).
    { intros n; induction n as [|n IHn]; [reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r, IHn by lia. reflexivity. }
    rewrite Zk. reflexivity. }
  (* q bounds |h| Rb *)
  set (sp := sup w (poly_M_with (bt_norm w) (bpow2 w k) pb yb)) in *.
  assert (Er : inject_Q q == inject_Q 4 * inject_Q sp * inject_Q rk * inject_Q hq).
  { unfold q, radius. rewrite <- !Qmult. reflexivity. }
  assert (Hq : abs h * Rb d p y (qpow 2 k) <= inject_Q q).
  { rewrite Ah, Er. unfold Rb. rewrite Erk.
    setoid_replace (inject_Q hq * (inject_Q 4 * Mw d p y (qpow 2 k) * inject_Q rk)) with ((inject_Q hq * inject_Q 4 * inject_Q rk) * Mw d p y (qpow 2 k)) by ring.
    setoid_replace (inject_Q 4 * inject_Q sp * inject_Q rk * inject_Q hq) with
      ((inject_Q hq * inject_Q 4 * inject_Q rk) * inject_Q sp) by ring.
    apply mul_le_compat_pos; auto. rewrite <- !Qmult. apply inject_Q_nonneg.
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; unfold QArith_base.Qle; simpl; lia. }
  assert (Hq4 : inject_Q q <= inject_Q (Qmake 1 4)) by (apply Qle; auto).
  assert (Hq2 : (1 + 1) * inject_Q q <= (1 : A)).
  { rewrite <- Q1, <- Qplus, <- Qmult. apply Qle. apply (Qle_trans _ (2 * Qmake 1 4)); [|unfold QArith_base.Qle; simpl; lia].
    apply Qmult_le_l; auto. reflexivity. }
  (* h is in the domain of the step: |h| = |h| (4 Rb rad) <= 4 q rad <= rad *)
  assert (Hh : abs h <= rad d p y (qpow 2 k)).
  { pose proof (rad_spec d p y (qpow 2 k)) as Es. pose proof (rad_nonneg d p y (qpow 2 k)) as R0.
    assert (E' : abs h == inject_Q 4 * (abs h * Rb d p y (qpow 2 k)) * rad d p y (qpow 2 k)).
    { setoid_replace (inject_Q 4 * (abs h * Rb d p y (qpow 2 k)) * rad d p y (qpow 2 k)) with (abs h * (inject_Q 4 * Rb d p y (qpow 2 k) * rad d p y (qpow 2 k))) by ring.
      rewrite Es. ring. }
    rewrite E' at 1.
    apply (le_trans _ (inject_Q 4 * inject_Q (Qmake 1 4) * rad d p y (qpow 2 k))).
    - rewrite !(mulC _ (rad d p y (qpow 2 k))). apply mul_le_compat_pos; auto.
      apply mul_le_compat_pos; [apply inject_Q_nonneg; unfold QArith_base.Qle; simpl; lia|]. apply (le_trans _ _ _ Hq Hq4).
    - rewrite <- Qmult. setoid_replace (inject_Q (4 * Qmake 1 4) : A) with (1 : A) by (rewrite <- Q1; apply injectQ_proper; reflexivity).
      rewrite mulC, mul1. apply le_refl. }
  split; auto. intros i Hi.
  rewrite Ht by auto. set (L := tuple_nth i Fb []) in *.
  assert (LL : length L = S Nmax)
    by (pose proof (Forall2_length (HF i Hi)) as El; unfold scaled_list in El; rewrite scale_list_length, taylor_list_length in El; unfold L; lia).
  rewrite LL. replace (S Nmax - S N)%nat with (Nmax - N)%nat by lia.
  (* the step size is exact on balls *)
  set (hb := {| m := Z.shiftl 1 (w - s); e := 0 |}).
  assert (Ih : inb w h hb).
  { split; [simpl; lia|]. apply near_inject_Q. unfold hb. cbn [m e].
    assert (Eq : Qeq (Qmake (Z.shiftl 1 (w - s)) (Z.to_pos (Z.shiftl 1 w))) hq).
    { unfold hq, Qeq. cbn [Qnum Qden]. rewrite !Z.shiftl_1_l.
      assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia).
      assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
      rewrite !Z2Pos.id by lia. rewrite <- Z.pow_add_r by lia. replace (w - s + s)%Z with w by lia. ring. }
    rewrite Eq. unfold Qminus. rewrite Qplus_opp_r. unfold QArith_base.Qle. simpl. lia. }
  (* the Taylor polynomial of order N on balls encloses the exact one *)
  set (TV := taylor_value_with vscale (fun k c => vscale ![k] c) (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y h).
  assert (E1 : I TV (taylor_value_with (bt_act w) (fun _ c => c) (skipn (Nmax - N) L) yb hb)).
  { refine (inbE_proper w _ _ _ (scaled_value p i N y h) _). unfold taylor_value_with. apply (eval_poly_act_rel I (inb w) vscale (bt_act w)).
    - exact I0.
    - exact Iadd.
    - intros c c' x x' Sc Rx. apply inbE_act; auto.
    - unfold scaled_list. rewrite <- (taylor_list_skipn (poly_lie_deriv p) (poly_comp1 i) Nmax N HN), <- scale_list_skipn.
      apply (taylor_coeffs_with_rel I I0 I1 Iadd Imul).
      + intros k' x x' Rx. exact Rx.
      + apply Forall2_skipn, HF; auto.
      + exact Hy.
    - exact Ih. }
  (* the truncation error: 2^k 2 q^(N+1) (taylor_error_on) *)
  set (err := (qpow 2 k * (2 * qpow q (S N)))%Q).
  assert (Q0' : QArith_base.Qle 0 err).
  { apply Qmult_le_0_compat; [apply qpow_nonneg; unfold QArith_base.Qle; simpl; lia|].
    apply Qmult_le_0_compat; [unfold QArith_base.Qle; simpl; lia|apply qpow_nonneg].
    unfold q. apply Qmult_le_0_compat; [|unfold hq, QArith_base.Qle; simpl; lia].
    unfold radius, sup. apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; unfold QArith_base.Qle; simpl; try lia. }
  apply (inbE_widen w TV _ _ _ w0 E1).
  2:{ pose proof (ulps_spec err) as U. pose proof (Qle_trans _ _ _ Q0' U) as V. unfold QArith_base.Qle in V. cbn [Qnum Qden] in V. lia. }
  pose proof (taylor_error_on d p y i (qpow 2 k) Hi (Time := A) (sol d p y (qpow 2 k)) (sol_ball d p y (qpow 2 k))
                (fun k c => vscale ![k] c) (fun k c => reflexivity _) h (le_trans _ _ _ Hh (rad_tmax d p y (qpow 2 k))) N (inject_Q q) Hq Hq2) as T.
  assert (Ex : vsub ((sol d p y (qpow 2 k) h) \_ i + y\_i) TV ==
               vsub (vadd (y\_i) (tuple_nth i (sol d p y (qpow 2 k) h) vzero)) TV).
  { apply vsub_proper; [|reflexivity]. rewrite alg_add, vaddC.
    rewrite (tuple_nth_indep (sol d p y (qpow 2 k) h) i 0 vzero Hi). reflexivity. }
  rewrite Ex. apply (le_trans _ _ _ T).
  apply (le_trans _ (inject_Q err)).
  - unfold err. rewrite !Qmult, <- (npow_inject_qpow q (S N)).
    set (P2 := (inject_Q (qpow 2 k) : A)). set (X := npow (inject_Q q : A) (S N)).
    assert (two : inject_Q 2 == (1 + 1 : A)) by (rewrite <- Q1, <- Qplus; reflexivity).
    rewrite two. apply le_iff_le0.
    setoid_replace (P2 * ((1 + 1) * X) - (1 + 1) * P2 * X) with (0 : A) by ring. apply le_refl.
  - apply (le_trans _ (inject_Q (Qmake (ulps w err) P))); [apply Qle; apply ulps_spec|].
    apply Qle. unfold QArith_base.Qle. simpl. lia.
Qed.
End BallStep.

Section Run.
Context `{CR : ConstructiveReals}.
Local Notation A := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
#[local] Existing Instance bt_setoid.
Variables (d : nat) (p : (@mpoly E (S d))^(S d)) (Nmax : nat).

(* pb and Fb enclose p and its derivative polynomials divided by k!, up to order Nmax, at precision w *)
Definition encl w (pb : (@mpoly Bt (S d))^(S d)) (Fb : (list (@mpoly Bt (S d)))^(S d)) :=
  trel (mrel (inbE w) (S d)) p pb /\
  forall i, (i < S d)%nat -> Forall2 (mrel (inbE w) (S d)) (scaled_list p i Nmax) (tuple_nth i Fb []).

Definition hstep (s : Z) : A := inject_Q (Qmake 1 (Z.to_pos (Z.shiftl 1 s))).

(* the exact solution after a step of size 2^-s, given that 2^-s is in its domain *)
Definition next k (y : E^(S d)) s : E^(S d) :=
  proj1_sig (seq_to_tuple (def := 0) (fun i => (sol d p y (qpow 2 k) (hstep s)) \_ i + y\_i) (S d)).

Lemma next_encl w k y s (yb : Bt^(S d)) :
  (forall i, (i < S d)%nat -> inbE w ((sol d p y (qpow 2 k) (hstep s)) \_ i + y\_i) (tuple_nth i yb (bt_zero w))) ->
  trel (inbE w) (next k y s) yb.
Proof.
  intros F i Hi a b. unfold next. destruct (seq_to_tuple _ _) as [t Ht]. cbn [proj1_sig].
  rewrite (tuple_nth_indep t i a 0), (tuple_nth_indep yb i b (bt_zero w)), Ht by auto. apply F; auto.
Qed.

Variables (wc : Z) (Hwc : (0 <= wc)%Z) (pc : (@mpoly Bt (S d))^(S d)) (Fc : (list (@mpoly Bt (S d)))^(S d)).
Hypothesis Hc : encl wc pc Fc.

(* the orders of the steps of l are at most Nmax *)
Definition orders_ok (l : list (nat * Z)) := Forall (fun x => (fst x <= Nmax)%nat) l.

(* the exact trajectory along the steps of l; the weights come from the steps on balls at
   precision wc, which must succeed, so that the steps are in the domain of the solution *)
Fixpoint exact_run (l : list (nat * Z)) (y : E^(S d)) (yb : Bt^(S d)) : E^(S d) :=
  match l with
  | [] => y
  | (N, s) :: l' =>
    match step wc pc Fc N s yb with
    | Some yb' => exact_run l' (next (weight_exp wc yb) y s) yb'
    | None => y
    end
  end.

(* runs on balls with the same step sizes, at any precision w and with any orders, enclose
   the exact trajectory *)
Lemma run_sound w (Hw : (0 <= w)%Z) pb Fb (He : encl w pb Fb) :
  forall l l' y yb yw r, orders_ok l -> orders_ok l' -> map snd l' = map snd l ->
  trel (inbE wc) y yb -> trel (inbE w) y yw -> run wc pc Fc l yb <> None ->
  run w pb Fb l' yw = Some r -> trel (inbE w) (exact_run l y yb) r.
Proof.
  induction l as [|[N s] l IH]; intros [|[N' s'] l'] y yb yw r O O' Es Hy Hyw Hr Hrun; try discriminate.
  - simpl in Hrun. injection Hrun as <-. auto.
  - cbn [map snd] in Es. injection Es as -> Es. inversion O as [|? ? HN Ol]; subst. inversion O' as [|? ? HN' Ol']; subst.
    cbn [fst] in HN, HN'. cbn [exact_run]. cbn [run] in Hr, Hrun.
    destruct (step wc pc Fc N s yb) as [yb'|] eqn:E1; [|contradiction].
    destruct (step w pb Fb N' s yw) as [yw'|] eqn:E'; [|discriminate].
    destruct (step_sound wc Hwc d p pc Fc Nmax N s y yb yb' (proj1 Hc) (proj2 Hc) HN Hy E1) as [Hh' Hc2].
    destruct (step_sound w Hw d p pb Fb Nmax N' s y yw yw' (proj1 He) (proj2 He) HN' Hyw E') as [Hw1 Hw2].
    apply (IH l' _ _ yw'); auto; [exact (next_encl wc _ y s yb' Hc2)|].
    apply next_encl. intros i Hi.
    set (k1 := weight_exp wc yb) in *. set (k2 := weight_exp w yw) in *.
    assert (Ew : (sol d p y (qpow 2 k2) (hstep s)) \_ i + y\_i == (sol d p y (qpow 2 k1) (hstep s)) \_ i + y\_i)
      by (apply ring_eq_plus_eq; [apply (tuple_nth_proper i _ _ (sol_weight d p y (qpow 2 k2) (qpow 2 k1) (hstep s) Hw1 Hh') 0 0 (reflexivity _))|reflexivity]).
    exact (inbE_proper w _ _ _ Ew (Hw2 i Hi)).
Qed.

(* the run along l, cut after j + 1 steps, is one step after the run cut after j steps *)
Lemma exact_run_prefix l : forall y yb j, orders_ok l -> trel (inbE wc) y yb -> (j < length l)%nat -> run wc pc Fc l yb <> None ->
  let s := nth j (map snd l) 0%Z in
  abs (hstep s) <= rad d p (exact_run (firstn j l) y yb) (qpow 2 (run_weight wc pc Fc l yb j)) /\
  exact_run (firstn (S j) l) y yb = next (run_weight wc pc Fc l yb j) (exact_run (firstn j l) y yb) s.
Proof.
  induction l as [|[N s] l IH]; intros y yb j O Hy J Hrun; [simpl in J; lia|]. cbn [run] in Hrun.
  inversion O as [|? ? HN Ol]; subst. cbn [fst] in HN.
  destruct (step wc pc Fc N s yb) as [yb'|] eqn:E1; [|contradiction].
  destruct (step_sound wc Hwc d p pc Fc Nmax N s y yb yb' (proj1 Hc) (proj2 Hc) HN Hy E1) as [Hh' Hc2].
  destruct j as [|j]; cbn [firstn map snd nth exact_run]; rewrite E1.
  - exact (conj Hh' eq_refl).
  - assert (W : run_weight wc pc Fc ((N, s) :: l) yb (S j) = run_weight wc pc Fc l yb' j)
      by (unfold run_weight; cbn [firstn run]; rewrite E1; reflexivity).
    rewrite W. apply IH; auto; [exact (next_encl wc _ y s yb' Hc2)|simpl in J; lia].
Qed.
End Run.
