From Stdlib Require Import Psatz.
From Stdlib Require Import List.
From Stdlib Require Import ZArith.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean.
Require Import composition algebralemmas.
Require Import abstractpowerseries.

Require Import polynomial.
From Stdlib Require Import Setoid.
From Stdlib Require Import Classes.SetoidClass.
From Stdlib Require Import SetoidList.
From Stdlib Require Import Classical.
Require Import tuple.
Require Import combinatorics.
Require Import ode.
Require Import polynomial.
Require Import odebounds.

Open Scope algebra_scope.
Section Analytic.

Context `{R : ConstructiveReals}.

Local Notation A := (CRcarrier R).

#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := A)).
(* Context `{AbstractPowerseries (A := A) (H := (H 0))  (H1 := _)   }. *)
(* Context `{norm_abs : forall x, 0 <= x -> norm x == x}. *)
Context {d : nat}.
Context {y0 : A^(S d)}.

Definition eval0 (f : mpoly (S d)) := eval_tuple f y0.

#[warnings="-postfix-notation-not-level-1"]
Notation "f {y0}" := (eval0 f) (at level 2).

Definition is_pos (x : A):= 0 <= x /\ not (x == 0). 
Definition fun_ps (f : (mpoly (S d))) (k : nat^(S d)) :=  t![k] * (Dx[k] (f)){y0}.
Record Analytic  := {
    f : (mpoly (S d))^(S d);
    M : A;
    r : A;
    M_pos : 1 <= M;
    r_nonneg : 0 <= r;
    Mr_ge1 : 1 <= M * r;
    (* 1/r <= 2^rlog: the coefficients of the solution are at most 2^rlog R^n *)
    rlog : nat;
    r_rlog : 1 <= npow (# 2) rlog * r;
    deriv_bound : forall i , i<(S d) -> strong_bound (fun_ps f\_i) (a_bound_series M r)
  }.

Definition fi_to_ps (F : Analytic) i (k : nat^(S d)) :=  fun_ps (F.(f)\_i) k.

Definition f_to_ps  (F : (Analytic))  :=  proj1_sig (seq_to_tuple (fi_to_ps F) (S d) (def := 0)).

Lemma f_to_ps_spec F  : forall i, i < (S d) -> (f_to_ps F)\_i = fi_to_ps F i.
Proof.
  intros.
  unfold f_to_ps.
  destruct (seq_to_tuple (fi_to_ps F) (S d) (def := 0)).
  simpl.
  rewrite e;auto.
Qed.

Lemma derive_rec_helper0 {n m} (a : mpoly n) i  :  derive_rec_helper i (d := m)  a 0 == a.
Proof.
  revert i.
  induction m;intros.
  simpl.
  reflexivity.
  simpl.
  destruct (destruct_tuple_cons 0) as [h0 [tl0 P]].
  setoid_rewrite vec0_cons in P.
  apply tuple_cons_ext in P.
  destruct P as [<- <-].
  simpl.
  apply IHm.
Qed.
Lemma derive_rec_0 {n m} (a : mpoly n)  :  derive_rec (d := m)  a 0 == a.
Proof.
  apply derive_rec_helper0.
Qed.

Definition analytic_solution_ps  (F : Analytic) (i : nat) (n : nat)  : A  :=  ![n] * (Fi F.(f) n i){y0}.
Definition powerseries_yi (F : Analytic) := y_i (f := f_to_ps F).


Lemma eval_sum_compat f N :  (sum f N){y0} == (sum (fun n => (f n){y0}) N).
Proof.
 unfold eval0.
 induction N.
 transitivity (eval_tuple (0 : mpoly (S d)) y0); [apply pmeval_proper; reflexivity|].
 rewrite zero_poly_eval; reflexivity.
 rewrite pmeval_proper; try apply sum_S.
 rewrite sum_S, mpoly_add_spec, IHN.
 reflexivity.
Qed.

Lemma eval_mul_compat f g : (f * g){y0} == f{y0} * g{y0}.
Proof. apply mpoly_mul_spec. Qed.

Lemma eval_plus_compat f g : (f + g){y0} == f{y0} + g{y0}.
Proof. apply mpoly_add_spec. Qed.

Instance eval0_proper : Proper (SetoidClass.equiv ==> SetoidClass.equiv) eval0.
Proof. intros a b Heq. unfold eval0. rewrite Heq. reflexivity. Qed.

Lemma fi_to_ps_0 F  i : i < S d -> (fi_to_ps F i 0) == (F.(f)\_i){y0}.
Proof.
  intros.
  unfold fi_to_ps.
  unfold fun_ps.
  rewrite inv_factt0.
  setoid_rewrite derive_rec_0.
  ring_simplify.
  reflexivity.
Qed.
Definition ps_add_y0 (F: Analytic) k i:= match k with
                                          | 0 => y0\_i
                                          | (S k') => powerseries_yi F k i
                                          end.
 

#[global] Instance derive_helper_proper_full `{PartialDifferentialRing } {e} j : Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (derive_rec_helper j (d:=e)).
Proof.
  intros a b eq n n' eq'.
  rewrite derive_helper_proper; try apply eq.
  revert j.
  induction e.
  simpl;reflexivity.
  simpl.
  destruct (destruct_tuple_cons n) as [n0 [nt ->]].
  destruct (destruct_tuple_cons n') as [n'0 [n't ->]].
  apply (tuple_cons_equiv) in eq'.
  destruct eq'.
  rewrite H1.
  intros.
  specialize (IHe _ _ H2 (S j)).
  rewrite nth_derivative_proper; try apply IHe.
  reflexivity.
Defined.

#[global] Instance derive_rec_proper_full `{PartialDifferentialRing } {e}  : Proper (SetoidClass.equiv ==> SetoidClass.equiv ==> SetoidClass.equiv) (derive_rec (d:=e)).
Proof.
  unfold derive_rec.
  apply derive_helper_proper_full.
Defined.

Instance fun_ps_proper : Proper (SetoidClass.equiv ==> SetoidClass.equiv) fun_ps. 
Proof.
  intros a b eq.
  unfold fun_ps.
  intros k.
  rewrite eq.
  reflexivity.
Defined.

Lemma fun_ps_sum (f : nat -> (mpoly (S d))) N : fun_ps (sum f (S N)) == sum (fun n=> (fun_ps (f n))) (S N).
Proof.
  intros k.
  unfold fun_ps.
  rewrite index_sum.
  rewrite derive_rec_sum.
  rewrite eval_sum_compat.
  induction N.
  rewrite !sum_1.
  ring.
  rewrite sum_mult.
  reflexivity.
Qed.

Lemma   inv_factt_nth1 {m} (k : nat^m) j : j < m -> t![ k] == # (S k \_ j) * t![ k + nth1 m j].
Proof.
  intros.
  generalize dependent j.
  induction m;intros.
  lia.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  rewrite !inv_factt_cons.
  destruct j.
  - rewrite !tuple_nth_cons_hd.
    simpl nth1.
    rewrite tuple_cons_plus.
    rewrite !inv_factt_cons.
    rewrite <-mulA.
    rewrite add0.
    replace (k0 + 1)%nat  with (S k0) by lia.
    apply ring_eq_mult_eq;try reflexivity.
    replace (![ S k0]) with (inv_Sn k0 * ![k0]) by reflexivity.
    rewrite <-mulA.
    rewrite ntimes_embed.
    rewrite inv_Sn_spec.
    ring.
  - rewrite !tuple_nth_cons_tl.
    simpl nth1.
    rewrite tuple_cons_plus.
    replace (k0 +0)%nat with k0 by lia.
    rewrite !inv_factt_cons.
    rewrite <-mulA, (mulC (# _)), mulA.
    apply ring_eq_mult_eq;try reflexivity.
    apply IHm;lia.
Qed.

Lemma   inv_factt_nth1' {m} (k : nat^m) j : j < m -> inv_Sn k\_j * t![ k] == t![ k + nth1 m j].
Proof.
  intros.
  rewrite (inv_factt_nth1 k j);auto.
  rewrite <-mulA, (mulC (inv_Sn _)).
  rewrite ntimes_embed.
  rewrite inv_Sn_spec.
  ring.
Qed.
Lemma fun_ps_mult  (f : (mpoly (S d))) (g : (mpoly (S d))) : (fun_ps (f*g)) == (fun_ps f) * (fun_ps g).
Proof.
  unfold fun_ps.
  intros.
  apply ps_eq_order.
  intros.
  generalize dependent f.
  generalize dependent g.
  generalize dependent k.
  induction n;intros.
  - apply order_zero_eq_zero in H.
    rewrite idx_index, (idx_index (_ * _)), !H, <-!idx_index.
    rewrite ps_mul0.
    rewrite !derive_rec_0.
    rewrite eval_mul_compat.
    rewrite inv_factt0.
    ring.
  - destruct (tuple_pred_spec' k);try (rewrite H;simpl;lia).
    rewrite idx_index, (idx_index (_ * _)), !H1, <-!idx_index.
    rewrite <-deriv_rec_next_pdiff;auto.
    symmetry.
    rewrite deriv_next_backward_full;auto.
    symmetry.
    rewrite <-inv_factt_nth1';auto.
    rewrite !mulA.
    apply ring_eq_mult_eq; try reflexivity.
    rewrite pdiff_mult.
    rewrite !derive_rec_plus.
    rewrite eval_plus_compat.
    ring_simplify.
    rewrite !IHn;auto;try (rewrite tuple_pred_order;lia).
    symmetry.
    rewrite index_proper.
    3:reflexivity.
    2:{
      apply pdiff_mult.
    }
    apply ring_eq_plus_eq.
    apply index_proper;try reflexivity.
    apply ring_eq_mult_eq; try reflexivity.
    intros j.
    rewrite deriv_next_full;auto.
    rewrite <-mulA.
    replace (j \_ (pred_index k) + 1)%nat with (S (j\_ (pred_index k))) by lia.
    rewrite <-(inv_factt_nth1 _ (pred_index k));auto.
    apply ring_eq_mult_eq; try reflexivity;auto.
    rewrite <-deriv_rec_next_pdiff;try rewrite tuple_pred_order; try lia;reflexivity.
    apply index_proper;try reflexivity.
    apply ring_eq_mult_eq; try reflexivity.
    intros j.
    rewrite deriv_next_full;auto.
    rewrite <-mulA.
    replace (j \_ (pred_index k) + 1)%nat with (S (j\_ (pred_index k))) by lia.
    rewrite <-(inv_factt_nth1 _ (pred_index k));auto.
    apply ring_eq_mult_eq; try reflexivity.
    rewrite <-deriv_rec_next_pdiff;try rewrite tuple_pred_order; try lia;reflexivity.
Qed.
  
Lemma fun_ps_D0  (f : (mpoly (S d))):  (fun_ps (D[0] f)) == D[0] (fun_ps f).
Proof.
  unfold fun_ps.
  intros k.
  destruct (destruct_tuple_cons k) as [i [t ->]].
  setoid_rewrite deriv_next.
  rewrite <-!mulA.
  replace (i+1)%nat with (S i) at 2 by lia.
  rewrite inv_factt_S_reverse.
  apply ring_eq_mult_eq; try reflexivity.
  rewrite deriv_rec_next.
  replace (S i) with (i+1)%nat by lia.
  reflexivity.
Qed.

Lemma fun_ps_D  (f : (mpoly (S d)))  j: (j < (S d)) -> (fun_ps (D[j] f)) == D[j] (fun_ps f).
Proof.
  unfold fun_ps.
  intros.
  intros k.
  setoid_rewrite deriv_next_full;auto.
  rewrite <-mulA.
  replace (k\_j+1)%nat with (S k\_j) at 1 by lia.
  apply ring_eq_mult_eq.
  apply inv_factt_nth1;auto.
  rewrite deriv_rec_next_pdiff;auto.
  reflexivity.
Qed.

Lemma F_ps_same (F : Analytic): forall n  i , (i < S d) ->  (fun_ps (Fi F.(f) (S n) i))  ==  (Fi (d:=(S d)) (A := ps) (f_to_ps F) (S n) i).
Proof.
  intros n.
  induction n.
  - intros.
    intros k.
    unfold fun_ps.
    rewrite IVP_F1;auto.
    setoid_rewrite (index_proper (R := R));  try rewrite IVP_F1; try reflexivity;auto.
    rewrite f_to_ps_spec;auto.
    unfold fi_to_ps, fun_ps.
    reflexivity.
  - intros.
     assert ((Fi (f F) (S (S n)) i) == (sum (fun j => (f F)\_j * (D[j] (Fi (f F) (S n) i))) (S d))) by (simpl;reflexivity).
     rewrite H0.
     rewrite Fi_S.
     rewrite fun_ps_sum.
     apply sum_ext.
     intros.
     rewrite fun_ps_mult.
     rewrite f_to_ps_spec;auto.
     unfold fi_to_ps.
     apply ring_eq_mult_eq; try reflexivity.
     rewrite fun_ps_D;auto.
     apply pdiff_proper.
     apply IHn;auto.
Qed.

Lemma y_ps_same (F : Analytic): forall i k, (i < S d) ->   analytic_solution_ps F i k  == ps_add_y0 F k i.
Proof.  
   intros.
   unfold ps_add_y0.
   unfold analytic_solution_ps.
   unfold powerseries_yi.
   destruct k.
   - simpl.
     ring_simplify.
     unfold eval0.
     rewrite poly_comp1_eval;auto.
     reflexivity.
   - 
     unfold y_i.
     pose proof (F_ps_same F k i H 0).
     rewrite <-H0.
     apply ring_eq_mult_eq;try reflexivity.
     unfold fun_ps.
     rewrite inv_factt0.
     rewrite derive_rec_0.
     ring.
Qed.

Lemma fast_cauchy_neighboring_proper f g: (forall n, f n == g n) -> fast_cauchy_neighboring f <-> fast_cauchy_neighboring g. 
Proof.
  intros.
  split;unfold fast_cauchy_neighboring;intros.
  rewrite <-!H.
  apply H0.
  rewrite !H; apply H0.
Qed.

Lemma fast_cauchy_neighboring_ps_proper f g x: (forall n, f n == g n) -> fast_cauchy_neighboring (fun n => (partial_sum (to_ps f) x n)) <-> fast_cauchy_neighboring (fun n => (partial_sum (to_ps g) x n)). 
Proof.
  intros.
  apply fast_cauchy_neighboring_proper.
  intros.
  unfold partial_sum.
  apply sum_ext.
  intros.
  rewrite !to_ps_simpl.
  rewrite H.
  reflexivity.
Qed.
 (* Local Lemma calc1 F :   # 2 * ntimes (S d) # (M F) * # (r F) <= # (Init.Nat.max 1 (2 * S d * M F * r F)). *)
 (* Proof. *)
 (*   setoid_replace (ntimes (A := A)( S d) # (M F)) with (ntimes (A := A) (S d) 1 * # (M F)). *)
 (*   rewrite <-ntimes_embed. *)
 (*   rewrite <-!(nat_mult_compat (A := A)). *)
 (*   apply ntimes_monotone;lia. *)
 (*   rewrite ntimes_embed. *)
 (*   setoid_replace (ntimes (A := A) (M F) 1) with ((ntimes (A := A) (M F) 1) * 1) at 1 by ring. *)
 (*   rewrite ntimes_mult. *)
 (*   ring. *)
 (* Qed. *)

 (* Local Lemma calc2 F :  ntimes (S d) # (M F) <= npow # 2 (Nat.log2_up (S d * M F)). *)
 (* Proof. *)
 (*    rewrite nat_pow_compat. *)
 (*   setoid_replace (ntimes (A := A)( S d) # (M F)) with (ntimes (A := A) (S d) 1 * # (M F)). *)
 (*   rewrite <-ntimes_embed. *)
 (*   rewrite <-!(nat_mult_compat (A := A)). *)
 (*   rewrite !ntimes_embed. *)
 (*   destruct (M F). *)
 (*   simpl. *)
 (*   replace (d * 0)%nat with 0%nat by lia. *)
 (*   simpl. *)
 (*   ring_simplify. *)
 (*   apply le_0_1. *)
 (*   rewrite <-!ntimes_embed. *)
 (*   apply ntimes_monotone. *)
 (*   apply Nat.log2_up_le_pow2; try lia. *)
 (*   rewrite !ntimes_embed. *)
 (*   setoid_replace (ntimes (A := A) (M F) 1) with ((ntimes (A := A) (M F) 1) * 1) at 1 by ring. *)
 (*   rewrite ntimes_mult. *)
 (*   ring. *)
 (* Qed. *)
 (* Definition analytic_solution_M F := # (S d) * F.(M). *)
Definition analytic_solution_M (Mf rf : A) : A := 1.
Definition analytic_solution_r (Mf rf : A) := (# (2 * Nat.max 2 (S d))) * Mf * rf.

 (* Definition analytic_solution_r F : {ry : nat | #2 * (ntimes (S d) #F.(M)) * #F.(r) <= #ry /\ 0 < ry   }. *)
 (* Proof. *)
 (*   exists (Nat.max 1 (2*(S d) * F.(M) * F.(r)))%nat. *)
 (*   split;try lia. *)
 (*   pose proof (ntimes_int (S d ) (M F)). *)
 (*   apply calc1. *)
 (* Defined. *)
 (* Definition analytic_solution_logM (F : Analytic) : {logM : nat | ntimes (S d) #F.(M) <= npow (#2) logM }. *)
 (*  Proof. *)
 (*    exists (Nat.log2_up ((S d) * F.(M))). *)
 (*    apply calc2. *)
 (*  Defined. *)


Definition to_ps_remove0 (f : nat -> A) := to_ps (fun n => match n with 0 => 0 | _ => f n end).

Lemma to_ps_rz0 f : (to_ps_remove0 f t(0)) == 0.
Proof.
  reflexivity.
Qed.
Lemma to_ps_rzs f k : (to_ps_remove0 f t(S k)) == to_ps f t(S k).
Proof.
 reflexivity.
Qed.
Lemma f_mps_bound F :tuple_bound_strong (f_to_ps F) t( a_bound_series F.(M) F.(r))\_0.
Proof.
  unfold tuple_bound_strong.
  intros;auto.
  pose proof (deriv_bound F).
  rewrite f_to_ps_spec;auto.
  apply H0;auto.
Qed.

 (* Definition bound_ps F := (a_bound_series (A := A) (analytic_solution_M F)  (analytic_solution_r F)). *)
Definition bound_ps F := (a_bound_series (R := R) (npow (# 2) F.(rlog))  (analytic_solution_r F.(M) F.(r))).

Lemma bound_solution F : forall i, i < (S d) -> (mps_bound (to_ps_remove0 ( (analytic_solution_ps F i))) (bound_ps F) ).
Proof.
Opaque ntimes embNat.
   intros.
   unfold mps_bound.
   intros k.
   destruct (destruct_tuple1 k) as [k0 ->].
   destruct k0.
   { rewrite to_ps_rz0.
     rewrite norm_zero_eq.
     rewrite order1d.
     simpl; unfold bound_ps.
     unfold analytic_solution_r.
     (* destruct (analytic_solution_logM F). *)
     (* destruct (analytic_solution_r F). *)
     unfold a_bound_series.
     change (0 <= npow (# 2) (rlog F) * npow (# (2 * Nat.max 2 (S d)) * M F * r F) 0).
     apply mul_pos_pos; [apply npow_pos; rewrite ntimes_embed; apply ntimes_nonneg, le_0_1|cbn [npow]; apply le_0_1].
     (* apply mul_pos_pos. *)
     (* rewrite ntimes_embed. *)
     (* apply le_0_n. *)
     (* apply F. *)
   }
   setoid_rewrite y_ps_same;try (simpl;lia).
   assert (rpos : 0 <= F.(r)) by apply r_nonneg.
   assert (Mpos : 0 <= F.(M))
    by (apply (le_trans _ _ _ (le_0_1)); apply F).
   (* rewrite ntimes_embed. *)
   (* apply ntimes_nonneg;apply le_0_1. *)
   (* assert (Mpos : 0 <= #F.(M)). *)
   (* rewrite ntimes_embed. *)
   (* apply ntimes_nonneg;apply le_0_1. *)
   (* destruct (destruct_tuple1 (S k0)) as [k0 ->]. *)
   pose proof (y_bound (f_bounded := (f_mps_bound F)) (rpos := rpos) (Mpos := Mpos)   i k0 H).
   unfold powerseries_yi.
   rewrite yt_spec in H0;auto.
   apply (le_trans _ _ _ H0).
   unfold bound_ps.
   rewrite order1d.
   unfold a_bound_series.
   rewrite to_ps_simpl.
   unfold analytic_solution_r.
   (* ntimes (S d) M (2 (S d) M r)^k0 <= 2^rlog R^(S k0) with R = 2 max(2, S d) M r *)
   set (c := # (2 * Nat.max 2 (S d)) : A). set (Rr := c * M F * r F).
   assert (c0 : 0 <= c) by (unfold c; rewrite ntimes_embed; apply ntimes_nonneg; apply le_0_1).
   assert (R0 : 0 <= Rr) by (unfold Rr; apply mul_pos_pos; [apply mul_pos_pos|]; auto).
   assert (Sd : ntimes (S d) (M F) == # (S d) * M F) by apply ntimes_spec.
   assert (Sdc : # (2 * S d) <= c) by (apply ntimes_monotone; lia).
   assert (Sdc1 : # (S d) <= c) by (apply (le_trans _ _ _ (ntimes_monotone (S d) (2 * S d) ltac:(lia))); exact Sdc).
   assert (P2 : 0 <= npow (# 2 : A) (rlog F)) by (apply npow_pos; rewrite ntimes_embed; apply ntimes_nonneg; apply le_0_1).
   assert (A1 : npow (# 2 * ntimes (S d) (M F) * r F) k0 <= npow Rr k0).
   { apply npow_monotone.
     - apply mul_pos_pos; [apply mul_pos_pos; [rewrite ntimes_embed; apply ntimes_nonneg; apply le_0_1|apply ntimes_nonneg; auto]|auto].
     - unfold Rr. rewrite Sd, <- mulA, <- nat_mult_compat. rewrite !(mulC _ (r F)). apply mul_le_compat_pos; auto.
       rewrite !(mulC _ (M F)). apply mul_le_compat_pos; auto. }
   assert (A2 : ntimes (S d) (M F) <= npow (# 2) (rlog F) * Rr).
   { rewrite Sd. apply (le_trans _ (c * M F)); [rewrite !(mulC _ (M F)); apply mul_le_compat_pos; auto|].
     setoid_replace (npow (# 2) (rlog F) * Rr) with (c * M F * (npow (# 2) (rlog F) * r F)) by (unfold Rr; ring).
     rewrite <- (mul1 (c * M F)) at 1. apply mul_le_compat_pos; [apply mul_pos_pos; auto|apply r_rlog]. }
   change (npow Rr (S k0)) with (Rr * npow Rr k0).
   setoid_replace (npow (# 2) (rlog F) * (Rr * npow Rr k0)) with ((npow (# 2) (rlog F) * Rr) * npow Rr k0) by ring.
   apply mul_le_le_compat_pos; auto.
   - apply ntimes_nonneg; auto.
   - apply npow_pos, mul_pos_pos; [apply mul_pos_pos; [rewrite ntimes_embed; apply ntimes_nonneg; apply le_0_1|apply ntimes_nonneg; auto]|auto].
Qed.
Transparent ntimes.


Lemma fast_cauchy_neighboring_r0 f x k : fast_cauchy_neighboring (fun n => partial_sum (to_ps_remove0 f) x (n + 1 + k)) -> fast_cauchy_neighboring (fun n => partial_sum (to_ps f) x (n + 1 + k)%nat).
Proof.
  intros C n.
  specialize (C (n)%nat).
  simpl.
  replace ( S n + 1 + k)%nat with (S ( n + 1 + k))%nat by lia.
  rewrite partial_sum_neighboring.
  simpl in C.
  replace (S n + 1 + k)%nat with (S ( n + 1 + k))%nat in C by lia.
  rewrite partial_sum_neighboring in C.
  replace (n + 1 + k)%nat with (S (n + k)) by lia.
  rewrite <-to_ps_rzs.
  replace (S (n + k))%nat with (n + 1 + k)%nat by lia.
  apply C.
Qed.

Definition solution_rinv (Mf Mr : A) := (inv_approx (analytic_solution_r Mf Mr)).
Lemma solution_rinv_spec (Mf Mr : A) : (1 <= Mf * Mr) -> analytic_solution_r Mf Mr  * solution_rinv Mf Mr == 1.
Proof.
  intros.
  unfold solution_rinv.
  apply inv_approx_spec.
  unfold analytic_solution_r.
  rewrite mulA.
  setoid_replace (1 : A) with (1 * 1 : A) by ring.
  apply mul_le_le_compat_pos; try (ring_simplify;apply le_0_1);auto.
  setoid_replace (1 : A) with (# 1)  by (rewrite ntimes_embed; simpl;ring).
  apply ntimes_monotone.
  lia.
Qed.

Transparent npow.
Definition analytic_modulus (F : Analytic) (t : A) i  : i<(S d) -> abs (t) <= inv2 * (solution_rinv F.(M) F.(r)) -> fast_cauchy_neighboring (fun n => partial_sum (to_ps (analytic_solution_ps F i)) t ( n + F.(rlog) + 1)).
Proof.
   intros.
   enough (E : fast_cauchy_neighboring (fun n => partial_sum (to_ps (analytic_solution_ps F i)) t ( n + 1 + F.(rlog)))).
   { intros n; specialize (E n); cbv beta in *.
     replace (S n + rlog F + 1)%nat with (S n + 1 + rlog F)%nat by lia.
     replace (n + rlog F + 1)%nat with (n + 1 + rlog F)%nat by lia.
     exact E. }
   pose proof (bound_solution F i H).
   unfold bound_ps in H1.
   apply fast_cauchy_neighboring_r0.
   (* destruct (analytic_solution_logM F) as [logM PM]. *)
   (* destruct (analytic_solution_r F) as [r pr]. *)
Opaque ntimes.
   simpl in *.
   (* (* assert (#(S r) * inv_Sn r == 1) by (rewrite ntimes_embed; apply inv_Sn_spec). *) *)
   (*  assert (mps_bound (to_ps_remove0 ( analytic_solution_ps F i)) (a_bound_series (npow #2 logM) # (S r))). *)
   (* { *)
   (*   intros k. *)
   (*   apply (le_trans _ _ _ (H7 k)). *)
   (*   unfold a_bound_series. *)
     
   (*   rewrite !to_ps_simpl. *)
   (*   unfold bound_ps; simpl. *)
   (*   apply mul_le_compat_pos; try apply npow_pos;try rewrite !ntimes_embed; try apply le_0_n. *)
   (*   apply npow_monotone; try rewrite ntimes_embed;try apply le_0_n. *)
   (*   rewrite <-ntimes_embed. *)
   (*   apply ntimes_monotone;lia. *)
   (* } *)

   intros n.
   pose proof (bounded_ps_modulus_spec  (to_ps_remove0  (analytic_solution_ps F i)) _ (analytic_solution_r F.(M) F.(r))  (solution_rinv F.(M) F.(r)) F.(rlog) t (solution_rinv_spec F.(M) F.(r) F.(Mr_ge1))  (le_refl _ ) H0 H1 n).
   unfold bps_modulus in H2.
   apply H2.
Qed.

Definition taylor_poly (F : Analytic) (i : nat) (n : nat)  : @poly (A).
Proof.
  induction n.
  apply [analytic_solution_ps F i 0%nat].
  apply (IHn ++ [analytic_solution_ps F i (S n)]).
Defined.


(* Definition taylor_error (F: Analytic) (k : nat) (n : nat) : A. *)
(* Proof. *)
(*    remember (ntimes (S d) F.(M)) as M. *)
(*    remember (inv_Sn (k*r+1)) as x. *)
(*    remember (1 - x) as y. *)
(*    assert (not (y == 0)). *)
(*    { *)
(*      intros Hy. *)
(*      rewrite Heqy in Hy. *)
(*      assert (x == 1) by (setoid_replace x with (x + (1 - x)) by rewrite Hy;ring). *)
(*      rewrite Heqx in H5. *)
(*      rewrite <-inv_Sn0 in H5. *)
(*      apply inv_Sn_injective in H5. *)
(*      lia. *)
(*    } *)
(*    apply (M * npow x (S n) * y). *)
(* Defined. *)

(* From Coq Require Import QArith. *)
(* Definition tail_error (F: Analytic) (q : Q) (n : nat) : Q. *)
(* Proof. *)
(*    destruct (analytic_solution_r F) as [r [pr1 pr2]]. *)
(*    remember ((S d) * F.(M))%nat as M. *)
(*    remember (q / (inject_Z (Z.of_nat r)) ) as x. *)
(*    remember (1 - x) as y. *)
(*    apply (inject_Z (Z.of_nat M) * (x ^ (Z.of_nat (S n))) * y). *)
(* Defined. *)
End Analytic.

