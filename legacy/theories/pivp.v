From Stdlib Require Import Psatz.
From Stdlib Require Import List.
From Stdlib Require Import ZArith.
Import ListNotations.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean.
Require Import risingfactorial.
Require Import composition.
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
Require Import realanalytic.


Section PolyOde.

Context `{RawFieldOps}. 


Record PIVP  {d} := {
  pf : A{x^d}^d;
  py0 : A^d
}.

Definition inject_nat n := inject_Q (QArith_base.inject_Z (Z.of_nat n)).
Definition inject_nat_inv (n : nat) :=inject_Q (QArith_base.Qmake 1 (Pos.of_nat n)).

Fixpoint inv_fact (n : nat) :=
  match n with
  | 0 => 1
  | (S n') => inject_nat_inv n  * inv_fact n'
 end.

Definition poly_to_ps {d} (p : A{x^d}) (k : nat^d) : A.
Proof.
  induction d.
  apply p.
  destruct (destruct_tuple_cons k) as [hd [tl P]].
  apply (IHd (nth hd p 0) tl).
Defined.

Local Definition Fi {d} (f : (tuple (S d) (@mpoly A (S d)))) (n i : nat) : list (@mpoly A (S d)).
Proof.
  induction n.
  apply (cons (poly_comp1 i) nil).
  apply (cons (sum (fun j =>  (tuple_nth j f 0) * (poly_pdiff j (hd 0 IHn))) (S d))  IHn).
Defined.

Definition pivp_F {d} (f : (tuple (S d) (@mpoly A (S d)))) n := proj1_sig (seq_to_tuple (def:=0) (Fi (d:=d) f n) (S d)).

Local Definition Fi_to_taylor {d} (l : list (@mpoly A (S d)))  : @poly A.
Proof.
induction l.
apply nil.
apply ( IHl ++ (cons (inv_fact (Datatypes.length IHl) * (poly_to_ps a 0)) nil)).
Defined.

Local Definition Fi_to_taylor' {d} (l : list (@mpoly A (S d))) (y0 : A^(S d))  : @poly A.
Proof.
induction l.
apply nil.
apply ( IHl ++ (cons (inv_fact (Datatypes.length IHl) * (eval_tuple a y0)) nil)).
Defined.
Local Definition poly_taylor {d} (p : @mpoly A (S d)^(S d))  n i := Fi_to_taylor (Fi p n i).

Definition approx' {d} (p : @mpoly A (S d)^(S d))  (t : A)  ( i n : nat) : A :=  (eval_poly (poly_taylor p n i)  t) .

Definition approx_pivp_raw {d} (p : PIVP (d:=(S d))) (t : A) (n : nat) : A^(S d) := let p' := shift_mpoly p.(pf) p.(py0)  in (proj1_sig (seq_to_tuple (def := 0) (fun i => approx' p'  t  i n) (S d)))+p.(py0).

Definition poly_norm {d} (p : A{x^d}) : A.
Proof.
  induction d.
  apply (abs p).
  induction p.
  apply 0.
  apply (IHp + (IHd a)).
Defined.


Definition poly_vec_bound {d} {e} (p : A{x^S d}^e)  : A.  
Proof.
  induction e.
  apply 0.
  destruct (destruct_tuple_cons p) as [p0 [tl P]].
  apply (max (poly_norm p0)  (IHe tl)).
Defined.

(* sum of |c_alpha| rho^|alpha| *)
Definition poly_norm_w {d} (rho : A) (p : A{x^d}) : A.
Proof.
  induction d.
  apply (abs p).
  induction p.
  apply 0.
  apply ((IHd a) + rho * IHp).
Defined.

Definition poly_vec_bound_w {d} {e} (rho : A) (p : A{x^S d}^e)  : A.
Proof.
  induction e.
  apply 0.
  destruct (destruct_tuple_cons p) as [p0 [tl P]].
  apply (max (poly_norm_w rho p0)  (IHe tl)).
Defined.

Definition approx_nb_error {d} (p : PIVP (d := (S d))) (t_factor :A) (n : nat) : A.
Proof.
  pose (p' := (shift_mpoly p.(pf) p.(py0))).
  pose (M := poly_vec_bound p').
  pose (M' := inject_nat ((S d)) * M).
  (* todo *)
  apply ( inject_nat 2 * npow (t_factor * M')  n).
Qed.

Definition min x y:= - (max (-x) (-y)).


(* bounds for the coefficients of p around y0 with weight rho = 2^k:
   |c_alpha| <= poly_M rho p y0 * (poly_r k p y0)^|alpha| *)
Definition poly_r {d} (k : nat) (p : @mpoly A d ^d ) (y0 : A^d):= npow (inject_nat_inv 2) k.
Definition poly_M {d} (rho : A) (p : @mpoly A (S d) ^ (S d)  ) (y0 : A^(S d)):= max rho (poly_vec_bound_w rho (shift_mpoly p y0)).

Definition approx_pivp_step {d} (p : PIVP (d:=(S d))) (t : A) (step_factor : A) (n : nat) : A * A^(S d) * A.
Proof.
  pose (p' := (shift_mpoly p.(pf) p.(py0))). 
  pose (M0 := (poly_M 1 p.(pf) p.(py0))).
  pose (r0 := (poly_r 0 p.(pf) p.(py0))).

  pose (M := (1 : A)).
  pose (r := inject_nat (2 * Nat.max 2 (S d)) * M0 * r0).
  pose (t1 := min t ((inv_approx r*step_factor))).
  pose (t_fact := (t1 * r)).
  pose (y1 := proj1_sig (seq_to_tuple (def := 0) (fun i => approx' p'  t1  n i) (S d))+p.(py0)).
  pose (err := M*inv_approx (1-t_fact) * npow (t_fact ) (S n)).
  apply (t1,y1,err).
Defined.

Definition approx_pivp_step' {d} (p : A{x^(S d)}^(S d)) (y0 : A^(S d)) (Fis : list (@mpoly A (S d))^(S d)) (step_factor : A) (n : nat) : A * A^(S d) * A.
Proof.
  pose (M0 := (poly_M 1 p y0)).
  pose (r0 := (poly_r 0 p y0)).
  (* pose (M := (analytic_solution_M M0 r0)). *)
  pose (r := inject_nat (2 * Nat.max 2 (S d)) * M0 * r0).
  pose (t1 := (inv_approx r*step_factor)).
  pose (t_fact := step_factor).
  pose (y1 := proj1_sig (seq_to_tuple (def := 0) (fun i => eval_poly (Fi_to_taylor' Fis\_i y0)  t1) (S d))).
  pose (err := inject_nat 2 * npow (t_fact ) (S n)).
  apply (t1,y1,err).
Defined.


Definition update_y0 {d} (p : PIVP (d:=d)) (y0 : A^d) := Build_PIVP d p.(pf) y0.

(* Definition approx_pivp_trajectory {d} (p : A{x^(S d)}^(S d)) (y0 : A^(S d)) (t0 : A) (step_factor : A) (n steps : nat) :  list (A * A^(S d)). *)
(* Proof. *)
(*    pose (Fis := pivp_F p n). *)
(*    revert y0 t0. *)
(*    induction steps;intros. *)
(*    apply [(t0,y0)]. *)
(*    pose (y_err := approx_pivp_step' p y0 Fis step_factor n). *)
(*    destruct (y_err) as [[t1 y1] err]. *)
(*    apply ((t0, y0) :: (IHsteps y1 (t0+t1))). *)
(* Defined. *)
Definition approx_pivp_trajectory {d} (p : A{x^(S d)}^(S d)) (y0 : A^(S d)) (t0 : A) (step_factor : A) (n steps : nat) :  list (A * A^(S d)).
Proof.
  (* pose (Fis := pivp_F p n). *)
  revert y0 t0.
  induction steps;intros.

  apply [(t0,y0)].
   pose (pi := Build_PIVP (S d) p y0).
  pose (y_err := approx_pivp_step pi 1 step_factor n).
  destruct (y_err) as [[t1 y1] err].
  apply ((t0, y0) :: (IHsteps y1 (t0+t1))).
Defined.

Definition approx_pivp_step_size {d} (p : A{x^(S d)}^(S d)) (y0 : A^(S d))  (step_factor : A)  : A.
Proof.
  pose (M0 := (poly_M 1 p y0)).
  pose (r0 := (poly_r 0 p y0)).
  pose (M := (1 : A)).
  pose (r := inject_nat (2 * Nat.max 2 (S d)) * M0 * r0).
  pose (t1 := (inv_approx r*step_factor)).
  apply t1.
Defined.

Definition approx_pivp_step'' {d} (p : A{x^(S d)}^(S d)) (y0 : A^(S d)) (Fis : list (@mpoly A (S d))) (t1 : A) (i : nat) : A.
Proof.
  pose (y1 := eval_poly (Fi_to_taylor' Fis y0)  t1).
  apply y1.
Defined.

Definition pivp_trajectory_fast {lim : (nat -> A) -> A} {d} (p : (@mpoly A (S d))^(S d)) (t0 : A) (y0 : A^(S d)) (steps : nat) :  list (A * (A^(S d))).
Proof.
  pose (Fis := pivp_F p 200).
  revert t0 y0.
  induction steps;intros.
  apply [(t0,y0)].
  pose (pi := Build_PIVP (S d) p y0).
  pose (t1 := (approx_pivp_step_size p y0 (inject_Q (QArith_base.Qmake 1 2)))).
  pose (f := (fun i n => approx_pivp_step'' p y0 (firstn n Fis\_i) t1 i)).
  pose proof (seq_to_tuple (def:=0) (fun i => lim (f i)) (S d)).
  apply ((t0, y0) :: (IHsteps (t0 + t1) (proj1_sig X))).
Defined.
End PolyOde.
Section AnalyticPoly.


Context `{R : ConstructiveReals}.


Local Notation A := (CRcarrier R).


#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Definition approx_pivp { d} := approx_pivp_raw (d := d) .
(* Local Fixpoint poly_taylor_acc {d} (p: @mpoly A (S d)^(S d)) (y0 : A) n i  acc  : @mpoly A 1:= *)
(*   match n with *)
(*     | 0 => y0 :: acc *)
(*    | (S n') => poly_taylor_acc p y0 n' i (((Fi (A := ps (A:=A)) (tuple_map poly_to_ps p) n i) 0)  :: acc) *)
(*   end. *)
Add Ring KRing: (ComRingTheory (A :=A)).
Definition max_order {d} (p : A{x^d}) : nat.
Proof.
  induction d.
  apply 0.
  induction p.
  apply 0.
  apply (Nat.max (S IHp) (IHd a)).
Defined.


Lemma max_order_cons {d} a (p : A{x^(S d)})  : max_order (a :: p : A{x^(S d)}) = Nat.max (S (max_order p)) (max_order a).
Proof.
  simpl;reflexivity.
Qed.


Lemma poly_to_ps_cons {d} (p : A{x^(S d)}) hd tl : poly_to_ps p (tuple_cons hd tl) = poly_to_ps (nth hd p 0) tl.
Proof.
 simpl.
 destruct (destruct_tuple_cons (tuple_cons hd tl)) as [hd' [tl' P]].
 apply tuple_cons_ext in P.
 destruct P as [-> ->].
 reflexivity.
Qed.
Lemma poly_to_ps0 {d} : poly_to_ps (0 : A{x^d}) == 0.
Proof.
  induction d.
  simpl;reflexivity.
  intros k.
  destruct (destruct_tuple_cons k) as [hd [tl ->]].
  rewrite poly_to_ps_cons.
  simpl;destruct hd;rewrite (IHd tl);reflexivity.
Qed.

Lemma max_order0 {d} : max_order (0 : A{x^d}) = 0.
Proof.
  destruct d.
  simpl;reflexivity.
  simpl.
  reflexivity.
Qed.




Lemma partial_index_to_ps {d} (p : A{x^(S d)}) i: partial_index (poly_to_ps p) i == poly_to_ps (nth i p 0).
Proof.
  unfold partial_index.
  intros k.
  rewrite poly_to_ps_cons;reflexivity.
Qed.
Lemma poly_norm_w_cons {d} rho a (p : A{x^(S d)}) : poly_norm_w rho (a :: p : A{x^(S d)}) = poly_norm_w rho a + rho * poly_norm_w rho (p : A{x^(S d)}).
Proof. reflexivity. Qed.

Lemma poly_norm_w_sum {d} rho (p : A{x^(S d)}) :  poly_norm_w rho p == (sum (fun i => npow rho i * (poly_norm_w rho (nth i p 0))) (length p)).
Proof.
  induction p.
  unfold sum;simpl;reflexivity.
  simpl length.
  rewrite poly_norm_w_cons, IHp, sum_S_fun, sum_mult.
  apply ring_eq_plus_eq; [simpl;ring|].
  apply sum_ext; intros.
  simpl nth.
  change (npow rho (S n)) with (rho * npow rho n).
  ring.
Qed.

Lemma sum_fin_monotone (f : nat -> A) m :(forall i, 0 <= f i ) -> (forall i, i >= m  -> f i == 0) -> forall d,  (sum f d) <= (sum f m). 
Proof.
  intros.
  assert (m <= d \/ d < m)%nat  as [Hd | Hd] by lia.
  rewrite (sum_fin _ m);auto;try apply le_refl.
  replace  m with (d + (m - d))%nat by lia.
  induction (m-d)%nat.
  replace (d+0)%nat with d by lia; apply le_refl.
  replace (d+(S n))%nat with (S (d + n)) by lia.
  rewrite sum_S.
  setoid_replace (sum f d) with (sum f d + 0) by ring.
  apply le_le_plus_le;auto.
Qed.

Lemma poly_norm_w_spec {d} rho (p : A{x^(d)}) n : 0 <= rho -> npow rho n * sum_order (poly_to_ps p) n <= poly_norm_w rho p.
Proof.
  intros Hr.
  revert n.
  induction d;intros.
  - destruct n.
    + setoid_replace (npow rho 0 * sum_order (poly_to_ps p) 0) with (sum_order (poly_to_ps p) 0) by (simpl;ring).
      apply le_refl.
    + change (sum_order (poly_to_ps p) (S n)) with (0 : A).
      setoid_replace (npow rho (S n) * 0) with (0 : A) by ring.
      apply abs_nonneg.
  - rewrite sum_order_next, poly_norm_w_sum, sum_mult.
    rewrite (sum_ext _ (fun i => npow rho i * (npow rho (n-i) * sum_order (partial_index (poly_to_ps p) i) (n-i)))).
    2: {
      intros i Hi.
      setoid_replace (npow rho i * (npow rho (n-i) * sum_order (partial_index (poly_to_ps p) i) (n-i))) with ((npow rho i * npow rho (n-i)) * sum_order (partial_index (poly_to_ps p) i) (n-i)) by ring.
      rewrite <-npow_plus.
      replace (i + (n-i))%nat with n by lia.
      reflexivity.
    }
    apply (le_trans _ (sum (fun i => npow rho i * (npow rho (n-i) * sum_order (partial_index (poly_to_ps p) i) (n-i))) (length p))).
    + apply sum_fin_monotone.
      * intros; apply mul_pos_pos; [apply npow_pos;auto|apply mul_pos_pos;[apply npow_pos;auto|apply sum_order_nonneg]].
      * intros.
        rewrite sum_order_zero_ps; [ring|].
        unfold partial_index.
        intros k.
        rewrite poly_to_ps_cons.
        enough (nth i p 0 = 0) as -> by apply poly_to_ps0.
        rewrite nth_overflow; try reflexivity;lia.
    + apply sum_le.
      intros.
      apply mul_le_compat_pos; [apply npow_pos;auto|].
      rewrite partial_index_to_ps.
      apply IHd.
Qed.

Lemma poly_vec_bound_w_cons {d e} rho p0 pt : poly_vec_bound_w (A:=A) (d:=d) (e:=(S e)) rho (tuple_cons p0 pt) == max (poly_norm_w rho p0) (poly_vec_bound_w rho pt).
Proof.
Opaque poly_norm_w.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons p0 pt)) as [p0' [pt' P]] eqn:E.
  setoid_rewrite E.
  clear E.
  apply tuple_cons_ext in P.
  destruct P as [-> -> ].
  reflexivity.
Qed.
Transparent poly_norm_w.

Lemma poly_vec_bound_w_spec {d} {e} rho (p : A{x^S d}^e) i n : 0 <= rho -> i < e -> npow rho n * sum_order  (poly_to_ps p\_i) n <= poly_vec_bound_w rho p.
Proof.
   intros Hr Hi.
   apply (le_trans _ _ _ (poly_norm_w_spec _ _ _ Hr)).
   generalize dependent i.
   induction e;intros; [lia|].
   destruct (destruct_tuple_cons p) as [p0 [pt ->]].
   rewrite poly_vec_bound_w_cons.
   destruct i.
   - rewrite tuple_nth_cons_hd.
     apply max_le_left.
  - rewrite tuple_nth_cons_tl.
    apply (le_trans _ _ _ (IHe _ i ltac:(lia))).
    apply max_le_right.
Qed.

Lemma two_nonneg : 0 <= (#2 : A).
Proof. rewrite ntimes_embed; apply ntimes_nonneg, le_0_1. Qed.

Lemma one_le_two_pow k : 1 <= npow (#2 : A) k.
Proof.
  setoid_replace (1 : A) with (npow (1 : A) k) by (rewrite npow1;reflexivity).
  apply npow_monotone; [apply le_0_1|].
  setoid_replace (1 : A) with (# 1) by (setoid_rewrite ntimes_embed;simpl;ring).
  apply ntimes_monotone;lia.
Qed.

 (* with weight 2^k the coefficients of order n are bounded by M 2^(-k n) *)
Lemma poly_bound_spec {d} k (p : A{x^S d}^S d) i : i < S d -> strong_bound (poly_to_ps p\_i) (a_bound_series (max (npow #2 k) (poly_vec_bound_w (npow #2 k) p)) (npow inv2 k)).
Proof.
  intros H n.
  unfold a_bound_series.
  rewrite to_ps_simpl.
  assert (Hr : 0 <= npow (#2 : A) k) by (apply npow_pos, two_nonneg).
  assert (E : npow (npow inv2 k) n * npow (npow #2 k) n == 1).
  {
    rewrite <-npow_mult.
    apply npow1.
    rewrite mulC.
    apply (npow_inv 1 k).
  }
  apply (le_trans _ (npow (npow inv2 k) n * (npow (npow #2 k) n * sum_order (poly_to_ps p\_i) n))).
  {
    setoid_replace (npow (npow inv2 k) n * (npow (npow #2 k) n * sum_order (poly_to_ps p\_i) n)) with ((npow (npow inv2 k) n * npow (npow #2 k) n) * sum_order (poly_to_ps p\_i) n) by ring.
    rewrite E.
    setoid_replace (1 * sum_order (poly_to_ps p\_i) n) with (sum_order (poly_to_ps p\_i) n) by ring.
    apply le_refl.
  }
  rewrite (mulC (max _ _)).
  apply mul_le_compat_pos; [apply npow_pos, npow_pos, inv2_pos|].
  apply (le_trans _ _ _ (poly_vec_bound_w_spec _ _ _ _ Hr H)).
  apply max_le_right.
Qed.

Lemma poly_to_ps_eval {d} (q : A{x^d}) :  poly_to_ps q 0 == q.[0].
Proof.
  induction d.
  simpl;reflexivity.
  rewrite vec0_cons.
  rewrite poly_to_ps_cons.
  rewrite IHd.
  rewrite vec0_cons.
  rewrite eval_tuple_cons_simpl.
  unfold eval_mpoly.
  rewrite const_to_mpoly_zero.
  destruct q.
  simpl.
  reflexivity.
  simpl.
  rewrite mulC, mul0,add0.
  reflexivity.
Qed.
#[global] Instance poly_to_ps_proper {d}: Proper (SetoidClass.equiv ==> SetoidClass.equiv )  (poly_to_ps (d:=d)).
Proof.
  intros a b eq.
  induction d.
  simpl;auto.
  simpl.
  intros k.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  apply IHd.
  apply eq.
Defined.

Lemma deriv_rec_0 {d e} (k : nat^e) : Dx[k] (0 : A{x^d}) == 0.
Proof.
  enough (forall i, derive_rec_helper i (0 : A{x^d}) k == (0 : A{x^d})).
  {
     unfold derive_rec.
     apply H.
  }
  induction e;intros.
  simpl;reflexivity.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  rewrite derive_rec_helper_next.
  rewrite nth_derivative_proper.
  2: apply IHe.
  induction k0.
  simpl.
  reflexivity.
  rewrite nth_derivative_S.
  simpl.
  rewrite poly_pdiff0.
  apply IHk0.
Qed.

Lemma deriv_rec_ntimes {d} (p : A{x^d}) (k : nat^d) n : (Dx[k] (ntimes n p)) == ntimes n (Dx[k] p).
Proof.
  induction n.
  simpl.
  apply deriv_rec_0.
  simpl ntimes.
  rewrite derive_rec_plus.
  rewrite IHn.
  reflexivity.
Qed.
 
Lemma ntimes_eval {d} (p : A{x^d}) n x : (ntimes n p).[x] == ntimes n (p.[x]).
Proof.
  induction n.
  simpl.
  rewrite zero_poly_eval.
  reflexivity.
  simpl.
  rewrite mpoly_add_spec.
  rewrite IHn.
  reflexivity.
Qed.

Lemma nth_derivative_0 {d} (p : A{x^d}) i : nth_derivative i p 0 == p.
Proof.
  simpl;reflexivity.
Qed.

Lemma poly_eval_0 {d} (p : A{x^S d}) : p.{0} == nth 0 p 0.
Proof.
  destruct p.
  simpl.
  setoid_rewrite nil_eval;reflexivity.
  simpl.
  unfold eval_mpoly.
  simpl.
  rewrite const_to_mpoly_zero.
  rewrite mulC,mul0,add0.
  reflexivity.
Qed.
Lemma pdiff_nth0 {d} (p : A{x^S d}) i :   D[i] (nth 0 p 0) == nth 0 (D[S i] p) 0. 
Proof.
  destruct p.
  simpl.
  setoid_rewrite poly_pdiff0.
  reflexivity.
  simpl.
  reflexivity.
Qed.
Lemma nth_derivative_nth0 {d} (p : A{x^S d}) i k :   nth_derivative i (nth 0 p 0) k == nth 0 (nth_derivative (S i) p k) 0. 
Proof.
  induction k.
  simpl;reflexivity.
  rewrite nth_derivative_S.
  rewrite nth_deriv_independent.
  rewrite IHk.
  rewrite pdiff_nth0.
  apply nth_proper_list.
  rewrite nth_derivative_S.
  rewrite nth_deriv_independent.
  reflexivity.
Qed.
Lemma derive_rec_helper_nth0 {d e} (p : A{x^S d}) (k : nat^e) i :   (derive_rec_helper i (nth 0 p 0) k) == nth 0 (derive_rec_helper (S i) p k) 0. 
Proof.
  revert i.
  induction e;intros.
  simpl;reflexivity.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  rewrite !derive_rec_helper_next.
  rewrite nth_derivative_proper.
  2: apply IHe.
  apply nth_derivative_nth0.
Qed.    

Lemma nth_derivative_poly_spec (p : A{x^1}) k : nth 0 (nth_derivative 0 p k) 0 == [k]! *  (nth k p 0).
Proof.
  revert p.
  induction k;intros.
  simpl;ring.
  rewrite nth_proper_list.
  2: apply nth_derivative_S.
  rewrite IHk.
  simpl (D[_]_).
  rewrite derive_poly_nth.
  rewrite ntimes_spec, <-mulA.
  apply ring_eq_mult_eq;try reflexivity.
  simpl.
  rewrite mulC.
  reflexivity.
Qed.
Lemma fun_ps_poly_ps {d} (p : A{x^S d}) : poly_to_ps p == fun_ps p (y0 := 0) .
Proof.
  intros k.
  enough (poly_to_ps p k == t![k] * (Dx[k] p).[0]).
  {
    rewrite H.
    unfold fun_ps.
    reflexivity.
  }

  induction d.
  simpl.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  unfold derive_rec.
  simpl.
  destruct (destruct_tuple_cons (tuple_cons k0 kt)) as [k0' [kt' P]].
  destruct (tuple_cons_ext _ _ _ _ P) as [<- <-].
  rewrite poly_eval_0.
  rewrite nth_derivative_poly_spec.
  rewrite mul1, <-mulA,(mulC ![k0]), fact_invfact, mulC,mul1.
  reflexivity.
  destruct (destruct_tuple_cons k) as [k0 [kt ->]].
  rewrite poly_to_ps_cons.
  rewrite IHd.

  enough ((Dx[ tuple_cons k0 kt] p) .[0] == [k0]! * ((Dx[kt] ((nth k0 p 0) : A{x^(S d)}))).[0]).
  {
    rewrite H.
    rewrite <-mulA.
    apply ring_eq_mult_eq;try reflexivity.
    rewrite inv_factt_cons.
    rewrite mulC,<-mulA.
    rewrite fact_invfact.
    ring.
  }
  generalize dependent p.
  induction k0;intros.
  - unfold derive_rec.
    rewrite derive_rec_helper_next.
    simpl factorial.
    ring_simplify.
    rewrite nth_derivative_0.
    rewrite vec0_cons.
    rewrite eval_tuple_cons_simpl.
    rewrite poly_eval_0.
    rewrite derive_rec_helper_nth0.
    reflexivity.
  - rewrite <-deriv_rec_next.
    rewrite IHk0.
    setoid_rewrite derive_poly_nth.
    rewrite deriv_rec_ntimes.
    rewrite ntimes_eval.
    rewrite ntimes_spec.
    rewrite <-mulA.
    apply ring_eq_mult_eq; try reflexivity.
    simpl;ring.
Qed.
      (*         Search nth_derivative (_ :: _). *)
(*         simpl. *)
(*         ring. *)
(*         destruct p. *)
(*         simpl. *)
(*         ring. *)
(*         rewrite idx_index, (idx_index (poly_to_ps _)).  *)
(*         Search (Dx[_] _). *)
(*          rewrite ps_derive_spec. *)
(*          rewrite P. *)
(*          simpl. *)
(*          rewrite E. *)
(*         ring_simplify. *)

(*       induction n. *)
(*       - intros. *)
(*         apply order_zero_eq_zero in H. *)
(*         rewrite H at 2. *)
(*         rewrite inv_factt0. *)
(*         rewrite idx_index, (idx_index (poly_to_ps _)).  *)
(*         rewrite H. *)
(*         rewrite derive_rec_0. *)
(*         ring. *)
(*      - intros. *)
(*        destruct (tuple_pred_spec' k); try (simpl in *;lia). *)
(*         rewrite idx_index, (idx_index (poly_to_ps _)).  *)
(*         rewrite H1. *)
(*         rewrite <-!idx_index. *)
(*         rewrite deriv_next_backward_full. *)
(*       rewrite ps_property_backwards. *)
(*       apply ring_eq_mult_eq;try reflexivity. *)
    
(*       revert k. *)
(* - *)
Lemma two_pow_inv2 k : npow (#2 : A) k * npow inv2 k == 1.
Proof. apply (npow_inv 1 k). Qed.

Definition analytic_poly {d} (k : nat) (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d))  : Analytic  (d := d) (y0 := 0) .
Proof.
  pose (p' := shift_mpoly p y0).
  unshelve eapply (Build_Analytic p' (poly_M (npow #2 k) p y0) (poly_r k p y0) _ _ _ k).
  - apply (le_trans _ _ _ (one_le_two_pow k)).
    apply max_le_left.
  - apply npow_pos, inv2_pos.
  - rewrite <-(two_pow_inv2 k).
    apply mul_le_le_compat_pos; [apply npow_pos, two_nonneg|apply npow_pos, inv2_pos|apply max_le_left|apply le_refl].
  - rewrite two_pow_inv2; apply le_refl.
  - intros.
    rewrite <-fun_ps_poly_ps.
    apply poly_bound_spec;auto.
Defined.



Definition approx {d} {y0} (F : (Analytic (d:=d) (y0 := y0) )) (t : A) i n :=  partial_sum (R := R) (to_ps  (analytic_solution_ps  (F ) i)) t (n + 1).

Lemma fast_cauchy_neighboring_approx {d} {y0} (F : (Analytic (d:=d) (y0 := y0) )) t i : abs t <=inv2 * (solution_rinv (d:=d)   F.(M) F.(r))-> i < S d -> fast_cauchy_neighboring (fun n => approx F t i (n + F.(rlog))).
Proof.
  intros.
  apply (analytic_modulus );auto.
Qed.


Definition ivp_r_max {d} {y0} (F : Analytic (d:=d) (y0 :=y0) )   := ((inv2 * solution_rinv (d:=d)   F.(M) F.(r))).
Definition ivp_solution_i {d} {y0} (F : Analytic (d:=d) (y0 :=y0) )  (i : nat) t  :  abs t <= (ivp_r_max F)  -> A.
Proof.
  intros.
  destruct (le_lt_dec i d); [|apply 0].
  assert (  fast_cauchy_neighboring  (fun n => approx  F t i (n + F.(rlog)))).
  {
    apply fast_cauchy_neighboring_approx;try lia.
    apply (le_trans _ _ _ H).
    apply le_refl.
  }
  exact (proj1_sig (has_limit (fun n => approx F t i (n + F.(rlog))) H0)).
Defined.

Lemma solution_r_pos  {d} {y0} (F : Analytic (d:=d) (y0 :=y0) ) : 0 <= solution_rinv F.(M) F.(r) (d:=d).
Proof.
  unfold solution_rinv.
  apply inv_approx_pos.
  unfold analytic_solution_r.
  rewrite mulA.
  setoid_replace 1 with (1 * 1) by ring.
  apply mul_le_le_compat_pos; try (ring_simplify;apply le_0_1); [|apply Mr_ge1].
  setoid_replace 1 with (# 1) by (setoid_rewrite ntimes_embed;simpl;ring).
  apply ntimes_monotone;lia.
Qed.
Definition ivp_solution_i_max {d} {y0} (F : Analytic (d:=d) (y0 :=y0) )  (i : nat)  : A * A.
Proof.
  assert (abs (ivp_r_max F) <= ivp_r_max F).
  {
    rewrite abs_pos;try apply le_refl.
    apply mul_pos_pos.
    apply inv2_pos.
    apply solution_r_pos.
  }
  apply ((ivp_r_max F), (ivp_solution_i F i (ivp_r_max F)) H).
Defined.

Definition ivp_solution_max  {d} {y0} (F : Analytic (d:=d) (y0 :=y0) ) : (A * ( A^(S d))).
Proof.
  destruct (seq_to_tuple ((fun i => snd (ivp_solution_i_max F i))) (S d) (def := 0)).
  apply ((ivp_r_max F) , x).
Defined.

Definition pivp_solution_ith {d} (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) (t : A) i := ivp_solution_i (analytic_poly 0 p y0) i t.


Lemma eval_poly_sum (p : poly) (x : A): eval_poly p x == sum (fun i => (nth i p 0) * npow x i ) (length p). 
Proof.
  induction p.
  simpl.
  reflexivity.
  unfold eval_poly2.
  simpl.
  rewrite sum_S_fun.
  rewrite IHp.
  apply ring_eq_plus_eq;try (simpl;ring).
  rewrite sum_mult.
  apply sum_ext.
  intros.
  simpl.
  ring.
Qed.

Lemma poly_taylor_length {d}  (p : (mpoly (S d) (A := A))^(S d))  i n : (length (poly_taylor p n i)) = n+1.
Proof.
 unfold poly_taylor.
 induction n.
 simpl;lia.
 simpl.
 rewrite length_app.
 simpl.
 rewrite IHn.
 simpl;lia.
Qed.
Lemma Fi_to_taylor_length {d} (l : list (@mpoly A (S d))) : length (Fi_to_taylor l) == length l.
Proof.
  induction l.
  simpl;reflexivity.
  simpl.
  rewrite length_app.
  rewrite IHl;simpl.
  lia.
Qed.

Lemma Fi_to_taylor_cons {d} (a : @mpoly A (S d)) (l : list (@mpoly A (S d))) : (Fi_to_taylor (a :: l)) = Fi_to_taylor l ++ [inv_fact (length l) * poly_to_ps a 0].
Proof.
  rewrite <-Fi_to_taylor_length.
  simpl.
  reflexivity.
Qed.

Lemma Fi_to_taylor_nth {d} (l : list (@mpoly A (S d))) i : i< length l -> nth i (Fi_to_taylor l) 0 ==  inv_fact i * (poly_to_ps (nth i (rev l) 0) 0).
Proof.
  intros.
  induction l.
  simpl in H.
  lia.
  rewrite Fi_to_taylor_cons.
  simpl in H.
  assert (i < length l \/ i = length l)%nat by (simpl;lia).
  destruct H0.
  -  rewrite app_nth1;[|rewrite Fi_to_taylor_length;auto].
     simpl rev.
     rewrite app_nth1; [|rewrite length_rev;auto].
     apply IHl;auto.
  -  rewrite H0.
     rewrite <-Fi_to_taylor_length, nth_middle, Fi_to_taylor_length.
     simpl rev.
     rewrite <-length_rev, nth_middle, length_rev;auto.
     reflexivity.
Qed.

Lemma Fi_length {d} (p : @mpoly A (S d) ^ (S d)) n i : length (Fi p n i) = S n.
Proof.
  induction n.
  reflexivity.
  simpl.
  setoid_rewrite IHn.
  lia.
Qed.

Lemma Fi_to_taylor_Fi_nth {d} (p : @mpoly A (S d) ^ (S d)) n i n0 : n0< S n -> nth n0 (Fi_to_taylor (Fi p n i)) 0 ==  inv_fact n0 * (poly_to_ps (nth (n-n0)%nat (Fi p n i) 0) 0).
Proof.
  intros.
  rewrite Fi_to_taylor_nth;[|rewrite Fi_length;auto].
  rewrite rev_nth; [|rewrite Fi_length;auto].
  rewrite Fi_length.
  replace (S n - S n0)%nat with (n - n0)%nat by lia.
  reflexivity.
Qed.
Local Lemma inv_fact_inv_factorial (n : nat) : inv_fact n == ![n].
Proof.
  induction n.
  reflexivity.
  simpl.
  rewrite IHn.
  unfold inject_nat_inv.
  rewrite Pos.of_nat_succ.
  apply ring_eq_mult_eq;try reflexivity.
Qed.


Lemma Fi_nth {d} (p : @mpoly A (S d) ^ (S d)) n i n0 : n0 < S n -> nth (n - n0) (Fi p n i) 0 == ode.Fi p n0 i.
Proof.
generalize dependent n0.
 induction n.
 - intros.
   replace (n0)%nat with 0%nat by lia.
   simpl.
   reflexivity.
 - intros.
   assert (n0 < S n \/ n0 = S n)%nat by lia.
   simpl Fi.
   destruct H0.
   +  replace (S n - n0)%nat with (S (n - n0))%nat by lia.
      rewrite nth_S.
      apply IHn;auto.
   +  rewrite H0.
      replace (S n - S n)%nat with 0%nat by lia.
      simpl nth.
      simpl ode.Fi.
      apply sum_ext.
      intros.
      apply mult_poly_proper; try reflexivity.
      replace (hd [] (Fi p n i)) with (nth 0 (Fi p n i) 0) by (destruct (Fi p n i);reflexivity).
      apply (mpoly_pdiff_proper (S d) n1).
      replace 0%nat with (n-n)%nat by lia.
      apply IHn;lia.
Qed.

Lemma approx_approx' {d} k (p : (mpoly (S d) (A := A))^(S d)) y0  t i n : approx' (shift_mpoly p y0) t i n == approx (analytic_poly k p y0) t i n.
Proof.
  unfold approx', approx, partial_sum.
  rewrite eval_poly_sum.
  rewrite poly_taylor_length.
  apply sum_ext.
  intros.
  apply ring_eq_mult_eq; try reflexivity.
  unfold to_ps, poly_taylor, analytic_solution_ps.
  rewrite Fi_to_taylor_Fi_nth, inv_fact_inv_factorial;try lia.
  apply ring_eq_mult_eq; try reflexivity.
  rewrite poly_to_ps_eval.
  simpl eval0.
  replace (eval0 (ode.Fi (shift_mpoly p y0) n0 i)) with ((ode.Fi (shift_mpoly p y0) n0 i).[0]) by reflexivity.
  rewrite Fi_nth;[reflexivity|lia].
Qed.    

Definition pivp_solution_ith_max_analytic {d} (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) i := let s := ivp_solution_i_max (analytic_poly 0 p y0) i in (fst s, snd s + y0\_i).
Definition pivp_r_max {d} k (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) := inv2 * (inv_approx (# (2 * Nat.max 2 (S d)) * (poly_M (d:=d) (npow #2 k) p y0)  * (poly_r (d:=S d) k p y0))).

Lemma pivp_r_max_spec {d} k p y0 : pivp_r_max (d:=d) k p y0 == ivp_r_max (analytic_poly k p y0).
Proof.
 unfold pivp_r_max, ivp_r_max, solution_rinv, analytic_solution_r.
 apply ring_eq_mult_eq;try reflexivity.
Qed.

Lemma fast_cauchy_approx' {d} k (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d))   (i : nat) t : (i <= d)%nat -> abs t <= (pivp_r_max k p y0)  -> fast_cauchy_neighboring (fun n => approx' (shift_mpoly p y0) t i (n + k)).
Proof.
  intros.
  intros m.
  rewrite !(approx_approx' k).
  apply (fast_cauchy_neighboring_approx (analytic_poly k p y0));try lia.
  apply (le_trans _ _ _ H0).
  apply le_refl.
Qed.

 (* the solution at t, using the coefficient bound with weight 2^k *)
Definition pivp_solution_i {d} k (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d))   (i : nat) t  :  abs t <= (pivp_r_max k p y0)  -> A.
Proof.
  intros.
  destruct (le_lt_dec i d); [|apply 0].
  apply (proj1_sig (has_limit (fun n => approx' (shift_mpoly p y0) t i (n + k)) (fast_cauchy_approx' k p y0 i t l H))).
Defined.

Lemma abs_le_pivpr {d} k (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) :  (abs (pivp_r_max k p y0) <= pivp_r_max k p y0).
Proof.
  rewrite !pivp_r_max_spec.
  rewrite abs_pos;try apply le_refl.
  apply mul_pos_pos.
  apply inv2_pos.
  apply solution_r_pos.
Qed.

Definition pivp_solution_i_max {d} (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d))  (i : nat)  : A := (pivp_solution_i 0 p y0 i (pivp_r_max 0 p y0) (abs_le_pivpr 0 p y0))+y0\_i.

Definition pivp_solution_max {d} (p : (@mpoly A (S d))^(S d)) (y0 : A^(S d)) :  (A * ( A^(S d))).
Proof.
  destruct (seq_to_tuple ((fun i => pivp_solution_i_max p y0 i)) (S d) (def := 0)).
  apply ((pivp_r_max 0 p y0) , x).
Defined.

Definition pivp_trajectory {d} (p : (@mpoly A (S d))^(S d)) (t0 : A) (y0 : A^(S d)) (steps : nat) :  list (A * (A^(S d))).
Proof.
  revert t0 y0.
  induction steps;intros.
  apply [(t0,y0)].
  pose proof (pivp_solution_max p y0).
  apply ((t0, y0) :: (IHsteps (t0 + fst X) (snd X))).
Defined.
Definition pivp_solve {d} (p : (@mpoly A (S d))^(S d)) (t0 : A) (y0 : A^(S d)) (steps : nat) : (A * (A ^ (S d))).
Proof.
  revert t0 y0.
  induction steps;intros.
  apply (t0,y0).
  pose proof (pivp_solution_max p y0).
  apply  (IHsteps (t0 + fst X) (snd X)).
Defined.

End AnalyticPoly.

(* for conveniently defining polynomials *)
Declare Scope poly_scope.

Delimit Scope poly_scope with poly.
Inductive PolyExpr : Type :=
| PConst : QArith_base.Q -> PolyExpr
| PVar : nat -> PolyExpr          (* e.g., Var 0 = x, Var 1 = y *)
| PAdd : PolyExpr -> PolyExpr -> PolyExpr
| PSub : PolyExpr -> PolyExpr -> PolyExpr
| POpp :  PolyExpr -> PolyExpr
| PMul : PolyExpr -> PolyExpr -> PolyExpr
| PPow : PolyExpr -> nat -> PolyExpr.

Notation "x + y" := (PAdd x y) : poly_scope.
Notation "- x" := (POpp x) : poly_scope.
Notation "x - y" := (PSub x y) : poly_scope.
Notation "x * y" := (PMul x y) : poly_scope.
Notation "x ^ n" := (PPow x n) (at level 30, right associativity) : poly_scope.

Coercion PConst : QArith_base.Q >-> PolyExpr.

Notation "'vx'" := (PVar 0) (only parsing) : poly_scope.
Notation "'vy'" := (PVar 1) (only parsing) : poly_scope.
Notation "'vz'" := (PVar 2) (only parsing) : poly_scope.
Notation "'v1'" := (PVar 3) : poly_scope.
Notation "'v2'" := (PVar 4) : poly_scope.
Notation "'v3'" := (PVar 5) : poly_scope.
Notation "'v4'" := (PVar 6) : poly_scope.


Record APIVP {d}:= {
    ivp_rhs : PolyExpr^d;
    ivp_y0 : QArith_base.Q^d
  }.
Section MakeIVP.
Context `{RawFieldOps}.
Definition make_poly  d (p : PolyExpr)  : (@mpoly A d).
Proof.
  induction p.
  - apply (const_to_mpoly d (inject_Q q)).
  - apply (poly_comp1 n).
  - apply (IHp1 + IHp2).
  - apply (IHp1 + const_to_mpoly d (opp 1) * IHp2).
  - apply (const_to_mpoly d (opp 1) * IHp).
  - apply (IHp1 * IHp2).
  - apply (npow IHp n).
Defined.
Definition vecp  {e} d  (p : PolyExpr^e)  : (@mpoly A d)^e := tuple_map (make_poly d) p.

Definition convert_pivp {d} (ivp : APIVP (d :=d)) : PIVP (d:=d) := {|
pf := vecp d ivp.(ivp_rhs);
py0 := tuple_map inject_Q ivp.(ivp_y0);
 |}.

End MakeIVP.
Section PIVP_step.
Context `{R : ConstructiveReals}.
Definition pivp_max_step {d}  (p : (PolyExpr )^(S d)) (y0 : QArith_base.Q^(S d)) := pivp_solution_max  (vecp (S d) p) (tuple_map inject_Q y0).
End PIVP_step.
