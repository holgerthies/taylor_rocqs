(*
   Transfer of relations through the polynomial functions

   If a relation between two types is preserved by the raw operations, then it is
   preserved by the functions on polynomials built from them. With "x lies in the ball
   b" as the relation, computations on balls enclose those on reals.

   Definitions:
     mrel R d == the relation R for the coefficients of polynomials in d variables
     trel R == the relation R for the components of tuples

   Main results:
     eval_tuple_rel, mpoly_composition_rel, make_poly_rel : the relation is preserved by
         these functions
     poly_norm_with_rel : the same for the weighted norm
*)
From Stdlib Require Import Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra archimedean formalsolution polynomial mpolynomial polydiff polyivp.
Import ListNotations.

Section Transfer.
Context {X Y : Type} `{SX : Setoid X} `{SY : Setoid Y}
        `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variable R : X -> Y -> Prop.
Hypothesis R0 : R 0 0.
Hypothesis R1 : R 1 1.
Hypothesis Radd : forall a b a' b', R a b -> R a' b' -> R (a + a') (b + b').
Hypothesis Rmul : forall a b a' b', R a b -> R a' b' -> R (a * a') (b * b').

Lemma nth_rel (p : list X) (q : list Y) i : Forall2 R p q -> R (nth i p 0) (nth i q 0).
Proof.
  intros F. revert i. induction F; intros [|i]; simpl; auto.
Qed.

Lemma sum_polyf_rel p q p' q' :
  Forall2 R p q -> Forall2 R p' q' -> Forall2 R (sum_polyf p p') (sum_polyf q q').
Proof.
  intros F. revert p' q'. induction F; intros p' q' F'; simpl; auto.
  destruct F'; constructor; auto.
Qed.

Lemma mult_polyf_rel p q p' q' :
  Forall2 R p q -> Forall2 R p' q' -> Forall2 R (mult_polyf p p') (mult_polyf q q').
Proof.
  intros F F'.
  assert (C : forall n i, R (convolution_coeff_rec p p' n i) (convolution_coeff_rec q q' n i)).
  { intros n i. induction i; simpl; apply Radd; auto; apply Rmul; apply nth_rel; auto. }
  assert (L : length p = length q /\ length p' = length q') by (split; eapply Forall2_length; eauto).
  destruct L as [L L'].
  assert (M : forall n, Forall2 R (mult_coefficients_rec p p' n) (mult_coefficients_rec q q' n)).
  { induction n; simpl; constructor; auto.
    unfold convolution_coeff. rewrite L, L'. apply C. }
  unfold mult_polyf, mult_coefficients.
  destruct F; [constructor|]. destruct F'; [constructor|].
  rewrite L, L'. apply M.
Qed.

Lemma eval_poly_rel p q x y : Forall2 R p q -> R x y -> R (eval_poly p x) (eval_poly q y).
Proof.
  intros F Rx. induction F; simpl; auto.
Qed.

Lemma sum_rel f g n : (forall i, (i < n)%nat -> R (f i) (g i)) -> R (sum f n) (sum g n).
Proof.
  intros F. unfold sum.
  assert (G : forall i, In i (seq 0 n) -> R (f i) (g i)) by (intros i Hi; apply in_seq in Hi; apply F; lia).
  clear F. induction (seq 0 n); simpl; auto.
  apply Radd; [apply G; left|apply IHl; intros; apply G; right]; auto.
Qed.

End Transfer.

Fixpoint mrel {X Y : Type} (R : X -> Y -> Prop) (n : nat) : @mpoly X n -> @mpoly Y n -> Prop :=
  match n return @mpoly X n -> @mpoly Y n -> Prop with
  | 0 => R
  | S n => Forall2 (mrel R n)
  end.

Definition trel {X Y : Type} (R : X -> Y -> Prop) {n} (t : X^n) (u : Y^n) :=
  forall i, (i < n)%nat -> forall a b, R (tuple_nth i t a) (tuple_nth i u b).

Lemma tuple_nth_indep {T n} (t : T^n) i a b : (i < n)%nat -> tuple_nth i t a = tuple_nth i t b.
Proof. destruct t as [l L]. simpl. intros. apply nth_indep. lia. Qed.

Lemma trel_intro {X Y : Type} `{SX : Setoid X} `{SY : Setoid Y} `{RX : @RawRing X SX} `{RY : @RawRing Y SY}
  (R : X -> Y -> Prop) n (t : X^n) (u : Y^n) : (forall i, (i < n)%nat -> R t\_i u\_i) -> trel R t u.
Proof. intros F i Hi a b. rewrite (tuple_nth_indep t i a 0), (tuple_nth_indep u i b 0); auto. Qed.

Section MTransfer.
Context {X Y : Type} `{SX : Setoid X} `{SY : Setoid Y}
        `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variable R : X -> Y -> Prop.
Hypothesis R0 : R 0 0.
Hypothesis R1 : R 1 1.
Hypothesis Radd : forall a b a' b', R a b -> R a' b' -> R (a + a') (b + b').
Hypothesis Rmul : forall a b a' b', R a b -> R a' b' -> R (a * a') (b * b').

Lemma mrel_ops n : mrel R n 0 0 /\ mrel R n 1 1 /\
  (forall a b a' b', mrel R n a b -> mrel R n a' b' -> mrel R n (a + a') (b + b')) /\
  (forall a b a' b', mrel R n a b -> mrel R n a' b' -> mrel R n (a * a') (b * b')).
Proof.
  induction n as [|n [Z [O [A M]]]]; [repeat split; auto|].
  repeat split.
  - constructor.
  - repeat constructor; auto.
  - intros. apply (sum_polyf_rel (mrel R n)); auto.
  - intros. apply (mult_polyf_rel (mrel R n)); auto.
Qed.

Lemma const_to_mpoly_rel n x y : R x y -> mrel R n (const_to_mpoly n x) (const_to_mpoly n y).
Proof. intros. induction n; simpl; auto. Qed.

Lemma eval_tuple_rel n (p : @mpoly X n) q t u : mrel R n p q -> trel R t u -> R (eval_tuple p t) (eval_tuple q u).
Proof.
  revert p q. induction n; intros p q Hp Ht; simpl; auto.
  destruct (destruct_tuple_cons t) as [x [t' ->]].
  destruct (destruct_tuple_cons u) as [y [u' ->]].
  apply IHn.
  - unfold eval_mpoly. apply (eval_poly_rel (mrel R n)); try apply mrel_ops; auto.
    apply const_to_mpoly_rel.
    specialize (Ht 0%nat ltac:(lia) 0 0). rewrite !tuple_nth_cons_hd in Ht. exact Ht.
  - intros i Hi a b. specialize (Ht (S i) ltac:(lia) a b). rewrite !tuple_nth_cons_tl in Ht. exact Ht.
Qed.
End MTransfer.

Section Composition.
Context {X Y : Type} `{SX : Setoid X} `{SY : Setoid Y}
        `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variable R : X -> Y -> Prop.
Hypothesis R0 : R 0 0.
Hypothesis R1 : R 1 1.
Hypothesis Radd : forall a b a' b', R a b -> R a' b' -> R (a + a') (b + b').
Hypothesis Rmul : forall a b a' b', R a b -> R a' b' -> R (a * a') (b * b').

Lemma to_mmpoly_rel n m (p : @mpoly X n) q : mrel R n p q -> mrel (mrel R m) n (to_mmpoly m p) (to_mmpoly m q).
Proof.
  revert p q. induction n; intros p q Hp; [apply (const_to_mpoly_rel R); auto|].
  induction Hp; simpl; constructor; auto.
Qed.

Lemma mpoly_composition_rel n m (p : @mpoly X n) q ps qs :
  mrel R n p q -> trel (mrel R m) ps qs -> mrel R m (mpoly_composition p ps) (mpoly_composition q qs).
Proof.
  intros Hp Hs. unfold mpoly_composition.
  destruct (mrel_ops R R0 R1 Radd Rmul m) as [Z [O [A M]]].
  apply (eval_tuple_rel (mrel R m)); auto.
  apply to_mmpoly_rel; auto.
Qed.

Lemma poly_comp1_rel m i : mrel R m (poly_comp1 i) (poly_comp1 i).
Proof.
  revert m. induction i; intros [|m]; simpl; auto; repeat constructor; auto;
    apply (mrel_ops R R0 R1 Radd Rmul).
Qed.

Lemma make_poly_rel {C : Type} `{RawRingWithOpp (A := C)} (inj1 : C -> X) (inj2 : C -> Y)
  (Hinj : forall c, R (inj1 c) (inj2 c)) n (p : PolyExpr C) : mrel R n (make_poly inj1 n p) (make_poly inj2 n p).
Proof.
  destruct (mrel_ops R R0 R1 Radd Rmul n) as [Z [O [Ad M]]].
  assert (Cn : forall c, mrel R n (const_to_mpoly n (inj1 c)) (const_to_mpoly n (inj2 c)))
    by (intros c; apply (const_to_mpoly_rel R), Hinj).
  induction p; cbn [make_poly PolyExpr_rect]; auto.
  - apply poly_comp1_rel.
  - induction n0; simpl; auto.
Qed.

Lemma shift_mpoly_rel d e (p : (@mpoly X (S d))^e) q y0 z0 :
  trel (mrel R (S d)) p q -> trel R y0 z0 -> trel (mrel R (S d)) (shift_mpoly p y0) (shift_mpoly q z0).
Proof.
  intros Hp Hy. unfold shift_mpoly.
  destruct (seq_to_tuple _ _) as [s Hs]. destruct (seq_to_tuple _ _) as [s' Hs'].
  apply trel_intro. intros i Hi. rewrite !(tuple_map_nth _ _ _ _ 0) by auto.
  apply mpoly_composition_rel; [apply Hp; auto|].
  apply trel_intro. intros j Hj. rewrite Hs, Hs' by auto.
  apply (mrel_ops R R0 R1 Radd Rmul); [apply poly_comp1_rel|apply (const_to_mpoly_rel R); apply Hy; auto].
Qed.
End Composition.

Section ActTransfer.
Context {X Y K1 K2 : Type} `{SX : Setoid X} `{SY : Setoid Y}
        `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variable R : X -> Y -> Prop.
Variable S : K1 -> K2 -> Prop.
Variables (act1 : K1 -> X -> X) (act2 : K2 -> Y -> Y).
Hypothesis R0 : R 0 0.
Hypothesis Radd : forall a b a' b', R a b -> R a' b' -> R (a + a') (b + b').
Hypothesis Ract : forall c c' x y, S c c' -> R x y -> R (act1 c x) (act2 c' y).

Lemma eval_poly_act_rel p q x y : Forall2 R p q -> S x y -> R (eval_poly_act act1 p x) (eval_poly_act act2 q y).
Proof. intros F Sx. induction F; simpl; auto. Qed.
End ActTransfer.

Section NormTransfer.
Context {X Y A B : Type} `{FA : RawFieldOps (A := A)} `{FB : RawFieldOps (A := B)}
        `{SX : Setoid X} `{SY : Setoid Y} `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variable R : X -> Y -> Prop.
Variable U : A -> B -> Prop.
Variables (n1 : X -> A) (n2 : Y -> B) (rho : A) (rho' : B).
Hypothesis Un : forall x y, R x y -> U (n1 x) (n2 y).
Hypothesis U0 : U 0 0.
Hypothesis Uadd : forall a b a' b', U a b -> U a' b' -> U (a + a') (b + b').
Hypothesis Umul : forall a b, U a b -> U (rho * a) (rho' * b).
Hypothesis Umax : forall a b a' b', U a b -> U a' b' -> U (max a a') (max b b').

Lemma poly_norm_with_rel n (p : @mpoly X n) q : mrel R n p q -> U (poly_norm_with n1 rho p) (poly_norm_with n2 rho' q).
Proof.
  revert p q. induction n; intros p q Hp; [apply Un, Hp|].
  induction Hp; [apply U0|].
  change (U (poly_norm_with n1 rho x + rho * poly_norm_with n1 rho (l : @mpoly X (S n)))
            (poly_norm_with n2 rho' y + rho' * poly_norm_with n2 rho' (l' : @mpoly Y (S n)))).
  apply Uadd; auto.
Qed.

Lemma poly_vec_bound_with_rel d e (p : (@mpoly X (S d))^e) q :
  trel (mrel R (S d)) p q -> U (poly_vec_bound_with n1 rho p) (poly_vec_bound_with n2 rho' q).
Proof.
  revert p q. induction e; intros p q Hp; [apply U0|].
  destruct (destruct_tuple_cons p) as [p0 [pt ->]]. destruct (destruct_tuple_cons q) as [q0 [qt ->]].
  rewrite !poly_vec_bound_with_cons. apply Umax.
  - apply poly_norm_with_rel. specialize (Hp 0%nat ltac:(lia) 0 0). rewrite !tuple_nth_cons_hd in Hp. exact Hp.
  - apply IHe. intros i Hi a b. specialize (Hp (S i) ltac:(lia) a b). rewrite !tuple_nth_cons_tl in Hp. exact Hp.
Qed.
End NormTransfer.

