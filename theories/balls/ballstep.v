(*
   Steps and runs of the solver on balls

   Definitions:
     y ∈[w] a == every component of the tuple y lies in the corresponding ball of a, at
         precision w
     weight_exp w y == k such that 2^k is about the largest norm of the y_i, and at
         least 1; the weight of the step from y is 2^k
     radius w k p y == an upper bound of the rate 4 M / 2^k (rate_bound in polystep.v)
     trunc_error N k r s == a bound of the truncation error of a step of size 2^-s and order N
     step p Fis N s y == the step of size 2^-s and order N from the balls y, if the step
         size is valid; Fis are the derivative polynomials, divided by k!
     run p Fis l y == the steps with the orders and exponents (N, s) in l
     encl d p N w pb Fb == the balls enclose the right-hand side p and its derivative
         polynomials up to order N at precision w
     run_weight p Fis l y k == j such that 2^j is the weight of step k of the run
     step_sizes l k == the size 2^-s of step k, for the exponents s in l

   Main results:
     step_sound : if a step of size h = 2^-s succeeds, then the local solution exists up
         to time h and its value there is in the resulting balls
     run_exact : a successful run gives a valid exact run (trajectory.v)
     run_sound : and every successful run with the same steps, at any precision and with
         any orders, encloses its points
*)
From Stdlib Require Import Psatz List ZArith QArith Qabs Qminmax Qround.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics powers formalsolution polynomial polyivp transfer.
Require Import normedspace polystep trajectory ball.
Import ListNotations.

Notation "y ∈[ w ] a" := (trel (inbE w) y a) (at level 70).

Section Step.
Context {Bt : Type} `{BO : BallOps Bt}.
Variable w : Z.
#[local] Instance step_ring : @RawRing ball _ := ball_rawRing w.
#[local] Instance step_opp : @RawRingWithOpp ball _ _ := ball_rawRingWithOpp w.
#[local] Instance step_ops : @RawFieldOps ball _ _ _ := ball_rawFieldOps w.
#[local] Existing Instance bt_setoid.
#[local] Instance step_bt_ring : @RawRing Bt bt_setoid := bt_rawRing w.

Definition bpow2 (k : nat) : ball := B (Z.shiftl 1 (w + Z.of_nat k)) 0.

Definition weight_exp {d} (y : Bt^(S d)) : nat :=
  Z.to_nat (Z.log2 (fold_right (fun i a => let nb := bt_norm w (tuple_nth i y (bt_zero w)) in
                                  Z.max a (Z.abs (m nb) + e nb))
                       0%Z (seq 0 (S d))) - w).

(* 4 M / rho for rho = 2^k *)
Definition radius {d} (k : nat) (p : (@mpoly Bt (S d))^(S d)) (y : Bt^(S d)) : Q :=
  (4 * sup w (poly_M_with (bt_norm w) (bpow2 k) p y) * Qmake 1 (two_pow k))%Q.

(* the truncation error 2 rho (4 M h / rho)^(N+1) for rho = 2^k, r = 4 M / rho and h = 2^-s *)
Definition trunc_error N k r s : Q := qpow 2 k * (2 * qpow (r * Qmake 1 (Z.to_pos (Z.shiftl 1 s))) (S N)).

(* the step of size h = 2^-s for r = 4 M / rho: it fails unless h <= rho / (16 M), i.e.
   q = r h <= 1/4; otherwise the i-th component is the value of the Taylor polynomial at
   h, widened by the truncation error tr and one ulp for the rounding *)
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

Definition step {d} (p : (@mpoly Bt (S d))^(S d)) Fis N s (y : Bt^(S d)) : option (Bt^(S d)) :=
  let k := weight_exp y in           (* rho = 2^k *)
  let r := radius k p y in           (* r = 4 M / rho *)
  step_at r (trunc_error N k r s) Fis N s y.

Lemma step_exp_range {d} p Fis N s (y y' : Bt^(S d)) : step p Fis N s y = Some y' -> (0 <= s <= w)%Z.
Proof.
  unfold step, step_at. cbv zeta. destruct andb eqn:C; [|discriminate]. intros _.
  rewrite !andb_true_iff, !Z.leb_le in C. lia.
Qed.

Fixpoint run {d} p Fis (l : list (nat * Z)) (y : Bt^(S d)) : option (Bt^(S d)) :=
  match l with [] => Some y | (N, s) :: l' =>
    match step p Fis N s y with Some y' => run p Fis l' y' | None => None end end.

Definition run_weight {d} p Fis l (y : Bt^(S d)) j : nat :=
  match run p Fis (firstn j l) y with Some b => weight_exp b | None => O end.
End Step.

Definition step_sizes (l : list Z) k : Q := Qmake 1 (Z.to_pos (Z.shiftl 1 (nth k l 0%Z))).

Lemma firstn_S {T} (l : list T) x n : (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l x].
Proof.
  revert n. induction l as [|a l IH]; intros [|n] L; simpl in L; try lia; [reflexivity|].
  cbn [firstn nth app]. rewrite <- IH by lia. reflexivity.
Qed.

Lemma run_app {Bt} `{BallOps Bt} {d} w (pb : (@mpoly Bt (S d))^(S d)) Fb l l' : forall y,
  run w pb Fb (l ++ l') y = match run w pb Fb l y with Some y' => run w pb Fb l' y' | None => None end.
Proof. induction l as [|[N s] l IH]; intros y; [reflexivity|]. cbn [run app]. destruct step; [apply IH|reflexivity]. Qed.

Lemma Forall2_skipn {X Y} (R : X -> Y -> Prop) l l' k : Forall2 R l l' -> Forall2 R (skipn k l) (skipn k l').
Proof. intros F. revert k. induction F; intros [|k]; simpl; auto. Qed.

Section ScaledList.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring SRing: (ComRingTheory (A := CRcarrier CR)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Definition scaled_list {d} (p : (@mpoly E (S d))^(S d)) i n : list (@mpoly E (S d)) :=
  scale_list (fun k c => (![k] *: c)%V) (taylor_list (poly_lie_deriv p) (poly_comp1 i) n).

Lemma scaled_value {d} (p : (@mpoly E (S d))^(S d)) i n y (h : CRcarrier CR) :
  (taylor_value_with vscale (fun _ c => c) (scaled_list p i n) y h ==
  taylor_value_with vscale (fun k c => (![k] *: c)) (taylor_list (poly_lie_deriv p) (poly_comp1 i) n) y h)%V.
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

(* the lists start with the highest order, so their last N + 1 elements are those up to order N *)
Definition encl d (p : (@mpoly E (S d))^(S d)) N w (pb : (@mpoly Bt (S d))^(S d)) (Fb : (list (@mpoly Bt (S d)))^(S d)) :=
  trel (mrel (inbE w) (S d)) p pb /\
  forall i, (i < S d)%nat -> let l := tuple_nth i Fb [] in
    Forall2 (mrel (inbE w) (S d)) (scaled_list p i N) (skipn (length l - S N) l).

Lemma encl_le d (p : (@mpoly E (S d))^(S d)) N Nmax v pb Fb : (N <= Nmax)%nat -> encl d p Nmax v pb Fb -> encl d p N v pb Fb.
Proof.
  intros HN [Hp HF]. split; [exact Hp|]. intros i Hi l. specialize (HF i Hi). cbv zeta in HF. fold l in HF.
  pose proof (Forall2_length HF) as El. unfold scaled_list in El. rewrite scale_list_length, taylor_list_length, length_skipn in El.
  apply (Forall2_skipn _ _ _ (Nmax - N)) in HF. rewrite skipn_skipn in HF.
  unfold scaled_list in HF. rewrite scale_list_skipn, (taylor_list_skipn (poly_lie_deriv p) (poly_comp1 i) Nmax N HN) in HF.
  replace (length l - S N)%nat with (Nmax - N + (length l - S Nmax))%nat by lia. exact HF.
Qed.

Lemma poly_M_upb d k (p : (@mpoly E (S d))^(S d)) pb y yb :
  trel (mrel I (S d)) p pb -> y ∈[w] yb ->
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

(* if the step of size h = 2^-s from the balls yb succeeds with result yb', then for every
   y in yb, the solution starting at y exists up to time h, and its value there is in yb' *)
Lemma step_sound d (p : (@mpoly E (S d))^(S d)) N pb Fb s (y : E^(S d)) yb yb' :
  encl d p N w pb Fb -> y ∈[w] yb -> step w pb Fb N s yb = Some yb' ->
  let h := (inject_Q (Qmake 1 (Z.to_pos (Z.shiftl 1 s))) : A) in
  let rho := qpow 2 (weight_exp w yb) in
  h <= max_step d p y rho /\ local_solution d p y rho h ∈[w] yb'.
Proof.
  intros [Hp HF] Hy Hs h rho. subst rho. set (k := weight_exp w yb). unfold step, step_at, trunc_error in Hs. fold k in Hs.
  set (q := (radius w k pb yb * Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q) in Hs.
  destruct (Qle_bool q (Qmake 1 4) && Z.leb 0 s && Z.leb s w)%bool eqn:C; [|discriminate].
  apply andb_prop in C as [C Cw]. apply andb_prop in C as [Cq Cs].
  apply Qle_bool_imp_le in Cq. apply Z.leb_le in Cs, Cw.
  destruct (seq_to_tuple _ _) as [t Ht] in Hs. injection Hs as <-.
  assert (UM : rhs_bound d p y (qpow 2 k) <= inject_Q (sup w (poly_M_with (bt_norm w) (bpow2 w k) pb yb)))
    by (rewrite (rhs_bound_poly_M_with d p y (qpow 2 k)); apply upb_sup; apply poly_M_upb; auto).
  set (hq := Qmake 1 (Z.to_pos (Z.shiftl 1 s))) in *.
  assert (Ah : abs h == inject_Q hq) by (unfold h; rewrite abs_inject_Q; reflexivity).
  set (rk := Qmake 1 (two_pow k)).
  assert (Erk : inject_Q (/ qpow 2 k) == (inject_Q rk : A)).
  { apply injectQ_proper. unfold rk. rewrite qpow2.
    assert (Zk : forall n, (2 ^ Z.of_nat n)%Z = Z.pos (two_pow n)).
    { intros n; induction n as [|n IHn]; [reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r, IHn by lia. reflexivity. }
    rewrite Zk. reflexivity. }
  set (sp := sup w (poly_M_with (bt_norm w) (bpow2 w k) pb yb)) in *.
  assert (Er : inject_Q q == inject_Q 4 * inject_Q sp * inject_Q rk * inject_Q hq).
  { unfold q, radius. rewrite <- !Qmult. reflexivity. }
  assert (Hq : abs h * rate_bound d p y (qpow 2 k) <= inject_Q q).
  { rewrite Ah, Er. unfold rate_bound. rewrite Erk.
    setoid_replace (inject_Q hq * (inject_Q 4 * rhs_bound d p y (qpow 2 k) * inject_Q rk)) with ((inject_Q hq * inject_Q 4 * inject_Q rk) * rhs_bound d p y (qpow 2 k)) by ring.
    setoid_replace (inject_Q 4 * inject_Q sp * inject_Q rk * inject_Q hq) with
      ((inject_Q hq * inject_Q 4 * inject_Q rk) * inject_Q sp) by ring.
    apply mul_le_compat_pos; auto. rewrite <- !Qmult. apply inject_Q_nonneg.
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; unfold QArith_base.Qle; simpl; lia. }
  assert (Hq4 : inject_Q q <= inject_Q (Qmake 1 4)) by (apply Qle; auto).
  assert (Hq2 : (1 + 1) * inject_Q q <= (1 : A)).
  { rewrite <- Q1, <- Qplus, <- Qmult. apply Qle. apply (Qle_trans _ (2 * Qmake 1 4)); [|unfold QArith_base.Qle; simpl; lia].
    apply Qmult_le_l; auto. reflexivity. }
  assert (Hh : abs h <= max_step d p y (qpow 2 k)).
  { pose proof (max_step_spec d p y (qpow 2 k)) as Es. pose proof (max_step_nonneg d p y (qpow 2 k)) as R0.
    assert (E' : abs h == inject_Q 4 * (abs h * rate_bound d p y (qpow 2 k)) * max_step d p y (qpow 2 k)).
    { setoid_replace (inject_Q 4 * (abs h * rate_bound d p y (qpow 2 k)) * max_step d p y (qpow 2 k)) with (abs h * (inject_Q 4 * rate_bound d p y (qpow 2 k) * max_step d p y (qpow 2 k))) by ring.
      rewrite Es. ring. }
    rewrite E' at 1.
    apply (le_trans _ (inject_Q 4 * inject_Q (Qmake 1 4) * max_step d p y (qpow 2 k))).
    - rewrite !(mulC _ (max_step d p y (qpow 2 k))). apply mul_le_compat_pos; auto.
      apply mul_le_compat_pos; [apply inject_Q_nonneg; unfold QArith_base.Qle; simpl; lia|]. apply (le_trans _ _ _ Hq Hq4).
    - rewrite <- Qmult. setoid_replace (inject_Q (4 * Qmake 1 4) : A) with (1 : A) by (rewrite <- Q1; apply injectQ_proper; reflexivity).
      rewrite mulC, mul1. apply le_refl. }
  split; [exact (le_trans _ _ _ (le_abs _) Hh)|]. intros i Hi a b.
  rewrite (tuple_nth_indep _ i a 0), (tuple_nth_indep _ i b (bt_zero w)) by auto.
  refine (inbE_proper w ((sol d p y (qpow 2 k) h) \_ i + y\_i) _ _ _ _);
    [rewrite local_solution_nth by exact Hi; apply addC|].
  rewrite Ht by auto. set (L := tuple_nth i Fb []) in *.
  set (hb := {| m := Z.shiftl 1 (w - s); e := 0 |}).
  assert (Ih : inb w h hb).
  { split; [simpl; lia|]. apply near_inject_Q. unfold hb. cbn [m e].
    assert (Eq : Qeq (Qmake (Z.shiftl 1 (w - s)) (Z.to_pos (Z.shiftl 1 w))) hq).
    { unfold hq, Qeq. cbn [Qnum Qden]. rewrite !Z.shiftl_1_l.
      assert (0 < 2 ^ s)%Z by (apply Z.pow_pos_nonneg; lia).
      assert (0 < 2 ^ w)%Z by (apply Z.pow_pos_nonneg; lia).
      rewrite !Z2Pos.id by lia. rewrite <- Z.pow_add_r by lia. replace (w - s + s)%Z with w by lia. ring. }
    rewrite Eq. unfold Qminus. rewrite Qplus_opp_r. unfold QArith_base.Qle. simpl. lia. }
  set (TV := taylor_value_with vscale (fun k c => vscale ![k] c) (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y h).
  assert (E1 : I TV (taylor_value_with (bt_act w) (fun _ c => c) (skipn (length L - S N) L) yb hb)).
  { refine (inbE_proper w _ _ _ (scaled_value p i N y h) _). unfold taylor_value_with. apply (eval_poly_act_rel I (inb w) vscale (bt_act w)).
    - exact I0.
    - exact Iadd.
    - intros c c' x x' Sc Rx. apply inbE_act; auto.
    - apply (taylor_coeffs_with_rel I I0 I1 Iadd Imul).
      + intros k' x x' Rx. exact Rx.
      + exact (HF i Hi).
      + exact Hy.
    - exact Ih. }
  set (err := (qpow 2 k * (2 * qpow q (S N)))%Q).
  assert (Q0' : QArith_base.Qle 0 err).
  { apply Qmult_le_0_compat; [apply qpow_nonneg; unfold QArith_base.Qle; simpl; lia|].
    apply Qmult_le_0_compat; [unfold QArith_base.Qle; simpl; lia|apply qpow_nonneg].
    unfold q. apply Qmult_le_0_compat; [|unfold hq, QArith_base.Qle; simpl; lia].
    unfold radius, sup. apply Qmult_le_0_compat; [apply Qmult_le_0_compat|]; unfold QArith_base.Qle; simpl; try lia. }
  apply (inbE_widen w TV _ _ _ w0 E1).
  2:{ pose proof (ulps_spec err) as U. pose proof (Qle_trans _ _ _ Q0' U) as V. unfold QArith_base.Qle in V. cbn [Qnum Qden] in V. lia. }
  pose proof (taylor_error d p y i (qpow 2 k) Hi (Time := A) (sol d p y (qpow 2 k)) (sol_germ d p y (qpow 2 k))
                (fun k c => vscale ![k] c) (fun k c => reflexivity _) h (le_trans _ _ _ Hh (max_step_le_tmax d p y (qpow 2 k))) N (inject_Q q) Hq Hq2) as T.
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

Variables (wc : Z) (Hwc : (0 <= wc)%Z) (pc : (@mpoly Bt (S d))^(S d)) (Fc : (list (@mpoly Bt (S d)))^(S d)).
Hypothesis Hc : encl d p Nmax wc pc Fc.

Definition orders_ok (l : list (nat * Z)) := Forall (fun x => (fst x <= Nmax)%nat) l.

Variables (l : list (nat * Z)) (Hl : orders_ok l) (y0 : E^(S d)) (yb : Bt^(S d)).
Hypotheses (Hy : y0 ∈[wc] yb) (Hrun : run wc pc Fc l yb <> None).

(* the steps of the run on balls at precision wc *)
Local Notation yr := (exact_run p y0 (fun k => qpow 2 (run_weight wc pc Fc l yb k)) (step_sizes (map snd l))).

Lemma run_exact n : (n <= length l)%nat ->
  run_valid p y0 (fun k => qpow 2 (run_weight wc pc Fc l yb k)) (step_sizes (map snd l)) n /\
  exists b, run wc pc Fc (firstn n l) yb = Some b /\ yr n ∈[wc] b.
Proof.
  induction n as [|n IH]; intros L; [split; [intros k K; lia|exists yb; split; [reflexivity|exact Hy]]|].
  destruct (IH ltac:(lia)) as [V [b [rate_bound Ib]]].
  pose proof (firstn_S l (O, 0%Z) n ltac:(lia)) as El.
  assert (R1 : run wc pc Fc (firstn (S n) l) yb <> None).
  { intros R0. apply Hrun. rewrite <- (firstn_skipn (S n) l), run_app, R0. reflexivity. }
  rewrite El, run_app, rate_bound in R1. rewrite El, run_app, rate_bound.
  assert (W : run_weight wc pc Fc l yb n = weight_exp wc b) by (unfold run_weight; rewrite rate_bound; reflexivity).
  assert (HN : (fst (nth n l (O, 0%Z)) <= Nmax)%nat) by (apply (proj1 (Forall_forall _ _) Hl), nth_In; lia).
  assert (Es : nth n (map snd l) 0%Z = snd (nth n l (O, 0%Z))) by exact (map_nth snd l (O, 0%Z) n).
  destruct (nth n l (O, 0%Z)) as [N s]. cbn [run fst snd] in *.
  destruct (step wc pc Fc N s b) as [b'|] eqn:E1; [|contradiction].
  destruct (step_sound wc Hwc d p N pc Fc s (yr n) b b' (encl_le d p N Nmax wc pc Fc HN Hc) Ib E1) as [Hh Ib'].
  rewrite <- W, <- Es in Hh, Ib'. split.
  - intros k K. destruct (Nat.eq_dec k n) as [->|Ne]; [|apply V; lia].
    split; [unfold Qlt; simpl; lia|exact Hh].
  - exists b'. split; [reflexivity|]. exact Ib'.
Qed.

Theorem run_sound w (Hw : (0 <= w)%Z) pb Fb (He : encl d p Nmax w pb Fb) yw (Hyw : y0 ∈[w] yw) n : (n <= length l)%nat ->
  forall l' r, orders_ok l' -> map snd l' = firstn n (map snd l) -> run w pb Fb l' yw = Some r -> yr n ∈[w] r.
Proof.
  induction n as [|n IH]; intros L l' r O Es Hr.
  - destruct l'; [|discriminate]. injection Hr as <-. exact Hyw.
  - rewrite (firstn_S _ 0%Z) in Es by (rewrite length_map; lia).
    destruct l' as [|[N s] l' _] using rev_ind; [symmetry in Es; apply app_eq_nil in Es as [_ Es]; discriminate|].
    rewrite map_app in Es. apply app_inj_tail in Es as [Es Es']. cbn [snd] in Es'.
    apply Forall_app in O as [O HN]. inversion HN as [|? ? HN' _]. cbn [fst] in HN'.
    rewrite run_app in Hr. destruct (run w pb Fb l' yw) as [b|] eqn:rate_bound; [|discriminate].
    specialize (IH ltac:(lia) l' b O Es rate_bound). cbn [run] in Hr.
    destruct (step w pb Fb N s b) as [b'|] eqn:E1; [|discriminate]. injection Hr as <-.
    destruct (step_sound w Hw d p N pb Fb s (yr n) b b' (encl_le d p N Nmax w pb Fb HN' He) IH E1) as [G1 Ib].
    destruct (proj1 (run_exact (S n) L) n (le_n _)) as [Hp G2].
    rewrite Es' in G1, Ib.
    assert (abs_le : forall z, inject_Q (step_sizes (map snd l) n) <= z -> abs (inject_Q (step_sizes (map snd l) n) : A) <= z)
      by (intros z X; rewrite abs_pos by (apply inject_Q_nonneg, Qlt_le_weak, Hp); exact X).
    intros i Hi a c. refine (inbE_proper w _ _ _ _ (Ib i Hi a c)).
    rewrite (tuple_nth_indep _ i a 0), (tuple_nth_indep (yr (S n)) i a 0) by exact Hi.
    cbn [exact_run]. rewrite !local_solution_nth by exact Hi. apply ring_eq_plus_eq; [reflexivity|].
    apply (tuple_nth_proper i _ _ (sol_radius_indep d p (yr n) _ _ _ (abs_le _ G1) (abs_le _ G2)) 0 0 (reflexivity _)).
Qed.
End Run.
