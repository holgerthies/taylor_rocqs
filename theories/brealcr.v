(* BReal as an instance of ConstructiveReals of the standard library.

   x < y is the type of levels k at which ball k of x lies below ball k of y (gap).
   Every function that returns such a level computes it from balls and rationals
   (gap_by, pw_level); only find_gap, the field CRltEpsilon, searches k = 0, 1, 2, ...
   (ConstructiveEpsilon).  The laws, which are propositions, are proved through the
   values toC x : CReal, since x < y has a level exactly if toC x < toC y
   (gap_sound, gap_complete). *)
From Stdlib Require Import ZArith QArith Qabs Psatz ConstructiveEpsilon.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib.Reals Require Import ConstructiveCauchyReals ConstructiveRcomplete.
From Stdlib.Reals.Abstract Require Import ConstructiveReals ConstructiveAbs.
Require Import algebra archimedean coqreals ball breal.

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

Definition two_pow (k : nat) : BReal := cinject_Q (Z.pos (pw k) # 1).

(* 1/x for x >= 2^-k, through the inverse of max 1 y for y = 2^k x >= 1 *)
Definition pos_inv (k : nat) (x : BReal) : BReal := cmul (two_pow k) (cinv (cmul (two_pow k) x)).

Lemma gap_zero_pos x k : gap (cinject_Q 0) x k -> 1 <= toC (cmul (two_pow k) x).
Proof.
  intros G. unfold gap, ball_upper, ball_lower in G. rewrite zero_ball in G.
  change (ball_center k (B 0 1)) with (0 # pw k) in G. change (ball_radius k (B 0 1)) with (1 # pw k) in G.
  rewrite toC_mul. unfold two_pow. rewrite toC_inject_Q.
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
  assert (M : toC (cmax cone (cmul (two_pow k) x)) == toC (cmul (two_pow k) x)).
  { rewrite toC_max, toC_one. apply max_of_le. exact Y1. }
  pose proof (inv_approx_spec _ (one_le_max (cmul (two_pow k) x))) as S.
  setoid_replace (toC (two_pow k) * inv_approx (toC (cmax cone (cmul (two_pow k) x))) * toC x)
    with ((toC (two_pow k) * toC x) * inv_approx (toC (cmax cone (cmul (two_pow k) x)))) by ring.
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
