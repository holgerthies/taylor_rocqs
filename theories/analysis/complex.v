(* The complex numbers over the constructive reals with the l1 norm |re x| + |im x|: a
   commutative normed Banach algebra (the l1 norm is submultiplicative).  Limits are taken
   componentwise. *)
From Stdlib Require Import QArith Qround Arith Psatz List.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean tuple maxnorm normedspace normedalgebra realpowers.

Section Complex.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Record cx := Cx { re : R; im : R }.

#[global] Instance cx_setoid : Setoid cx.
Proof.
  exists (fun x y => re x == re y /\ im x == im y). split.
  - intros x; split; reflexivity.
  - intros x y [A B]; split; symmetry; auto.
  - intros x y z [A B] [C D]; split; etransitivity; eauto.
Defined.

#[global] Instance cx_rawRing : @RawRing cx _ :=
  {| zero := Cx 0 0; one := Cx 1 0; add x y := Cx (re x + re y) (im x + im y);
     mul x y := Cx (re x * re y - im x * im y) (re x * im y + im x * re y) |}.
Definition cx_opp (x : cx) := Cx (- re x) (- im x).
#[global] Instance cx_rawRingWithOpp : @RawRingWithOpp cx _ _ := {| opp := cx_opp |}.

#[global] Instance cx_semiRing : SemiRing (A := cx).
Proof.
  constructor; try (intros; split; simpl; ring).
  - intros x x' [E1 E2] y y' [E3 E4]. split; simpl; [rewrite E1, E3|rewrite E2, E4]; reflexivity.
  - intros x x' [E1 E2] y y' [E3 E4]. split; simpl; rewrite E1, E2, E3, E4; reflexivity.
Defined.

#[global] Instance cx_ring : Ring (A := cx).
Proof.
  constructor.
  - intros [a b] [a' b'] [E1 E2]. cbn [re im] in E1, E2. split; cbn [opp cx_rawRingWithOpp cx_opp re im]; [rewrite E1|rewrite E2]; reflexivity.
  - intros [a b]. split; cbn [add opp zero cx_rawRing cx_rawRingWithOpp cx_opp re im]; ring.
Defined.

Definition cx_scale (a : R) (x : cx) := Cx (a * re x) (a * im x).

#[global] Instance cx_vector_space : VectorSpace cx.
Proof.
  refine {| vzero := zero; vadd := add; vopp := cx_opp; vscale := cx_scale |}; unfold cx_scale, cx_opp;
    try (intros; split; cbn [re im add mul zero one cx_rawRing]; ring).
  all: try (intros [a b] [a' b'] [E1 E2]; split; cbn [re im] in *; rewrite ?E1, ?E2; reflexivity).
  all: try (intros x x' [E1 E2] y y' [E3 E4]; split; simpl; rewrite ?E1, ?E2, ?E3, ?E4; reflexivity).
  all: try (intros x x' [E1 E2]; split; simpl; rewrite ?E1, ?E2; reflexivity).
  all: try (intros a a' Ea x x' [E1 E2]; split; simpl; rewrite ?Ea, ?E1, ?E2; reflexivity).
Defined.

Lemma le_plus_nonneg_r (a b : R) : 0 <= b -> a <= a + b.
Proof. intros Hb. setoid_replace a with (a + 0) at 1 by ring. apply le_le_plus_le; [apply le_refl|exact Hb]. Qed.

Lemma abs_le_sum_l (a b : R) : abs a <= abs a + abs b.
Proof. apply le_plus_nonneg_r, abs_nonneg. Qed.

Lemma abs_le_sum_r (a b : R) : abs b <= abs a + abs b.
Proof. rewrite (addC (abs a)). apply abs_le_sum_l. Qed.

Lemma abs_minus_le (a b : R) : abs (a - b) <= abs a + abs b.
Proof. unfold minus. rewrite <- (abs_opp b). apply abs_triangle. Qed.

(* the l1 norm *)
Definition cnorm (x : cx) : R := abs (re x) + abs (im x).

Lemma cnorm_nonneg x : 0 <= cnorm x.
Proof. unfold cnorm. setoid_replace (0 : R) with (0 + 0 : R) by ring. apply le_le_plus_le; apply abs_nonneg. Qed.

#[global] Instance cx_normed_space : NormedSpace cx.
Proof.
  refine {| norm := cnorm |}.
  - intros x x' [E1 E2]. unfold cnorm. rewrite E1, E2. reflexivity.
  - intros x Hx. unfold cnorm in Hx.
    assert (Z : forall a b : R, abs a + abs b == 0 -> abs a == 0).
    { intros a b H. apply le_anti_sym; [|apply abs_nonneg].
      rewrite <- H. apply abs_le_sum_l. }
    split; simpl; apply abs_zero; [exact (Z _ _ Hx)|]. rewrite addC in Hx. exact (Z _ _ Hx).
  - intros a x. unfold cnorm. simpl. rewrite !abs_mult. ring.
  - intros x y. unfold cnorm. simpl.
    apply (le_trans _ ((abs (re x) + abs (re y)) + (abs (im x) + abs (im y)))).
    + apply le_le_plus_le; apply abs_triangle.
    + setoid_replace ((abs (re x) + abs (re y)) + (abs (im x) + abs (im y)))
        with ((abs (re x) + abs (im x)) + (abs (re y) + abs (im y))) by ring. apply le_refl.
Defined.

#[global] Instance cx_normed_algebra : NormedAlgebra cx.
Proof.
  constructor; intros; try reflexivity.
  - split; simpl; ring.
  - change (cnorm (x * y) <= cnorm x * cnorm y). unfold cnorm. simpl.
    apply (le_trans _ ((abs (re x) * abs (re y) + abs (im x) * abs (im y)) + (abs (re x) * abs (im y) + abs (im x) * abs (re y)))).
    + apply le_le_plus_le.
      * rewrite <- !abs_mult. apply abs_minus_le.
      * rewrite <- !abs_mult. apply abs_triangle.
    + setoid_replace ((abs (re x) * abs (re y) + abs (im x) * abs (im y)) + (abs (re x) * abs (im y) + abs (im x) * abs (re y)))
        with ((abs (re x) + abs (im x)) * (abs (re y) + abs (im y))) by ring. apply le_refl.
Defined.

(* limits: the components converge; |x - x_n| <= |x - x_m| + |x_m - x_n| <= 2 2^-m + 2^-n *)
#[global] Instance cx_banach_space : BanachSpace cx.
Proof.
  constructor. intros xn F.
  assert (Fr : fast_cauchy_neighboring (fun n => re (xn n))).
  { intros n. eapply le_trans; [|apply (F n)]. apply abs_le_sum_l. }
  assert (Fi : fast_cauchy_neighboring (fun n => im (xn n))).
  { intros n. eapply le_trans; [|apply (F n)]. apply abs_le_sum_r. }
  destruct (has_limit _ Fr) as [a A]. destruct (has_limit _ Fi) as [b B].
  exists (Cx a b). intros n. change (cnorm (vsub (Cx a b) (xn n)) <= npow inv2 n). unfold cnorm. simpl.
  apply le_closed. intros eps Heps.
  set (m := (n + Z.to_nat (Qceiling (2 / eps)))%nat).
  (* |x_m - x_n| <= 2^-n *)
  assert (Tr : abs (re (xn m) - re (xn n)) + abs (im (xn m) - im (xn n)) <= npow inv2 n).
  { assert (Tl : forall k, abs (re (xn (n + k)) - re (xn n)) + abs (im (xn (n + k)) - im (xn n)) <= npow inv2 n - npow inv2 (n + k)).
    { induction k as [|k IH].
      - rewrite Nat.add_0_r.
        assert (Z0 : forall u : R, abs (u - u) == 0) by (intros u; apply abs_zero; ring).
        rewrite !Z0, Nat.add_0_r. match goal with |- _ <= ?r => setoid_replace (0 + 0 : R) with r by ring end. apply le_refl.
      - rewrite Nat.add_succ_r.
        apply (le_trans _ ((abs (re (xn (S (n + k))) - re (xn (n + k))) + abs (im (xn (S (n + k))) - im (xn (n + k))))
                          + (abs (re (xn (n + k)) - re (xn n)) + abs (im (xn (n + k)) - im (xn n))))).
        + setoid_replace (re (xn (S (n + k))) - re (xn n)) with ((re (xn (S (n + k))) - re (xn (n + k))) + (re (xn (n + k)) - re (xn n))) by ring.
          setoid_replace (im (xn (S (n + k))) - im (xn n)) with ((im (xn (S (n + k))) - im (xn (n + k))) + (im (xn (n + k)) - im (xn n))) by ring.
          eapply le_trans; [apply le_le_plus_le; apply abs_triangle|].
          setoid_replace ((abs (re (xn (S (n + k))) - re (xn (n + k))) + abs (re (xn (n + k)) - re (xn n)))
                          + (abs (im (xn (S (n + k))) - im (xn (n + k))) + abs (im (xn (n + k)) - im (xn n))))
            with ((abs (re (xn (S (n + k))) - re (xn (n + k))) + abs (im (xn (S (n + k))) - im (xn (n + k))))
                  + (abs (re (xn (n + k)) - re (xn n)) + abs (im (xn (n + k)) - im (xn n)))) by ring. apply le_refl.
        + rewrite Nat.add_succ_r. setoid_replace (npow (inv2 : R) n - npow inv2 (S (n + k)))
            with (npow (inv2 : R) (S (n + k)) + (npow inv2 n - npow inv2 (n + k))) by (rewrite <- (inv2_double (n + k)); ring).
          apply le_le_plus_le; [apply (F (n + k)%nat)|exact IH]. }
    eapply le_trans; [apply Tl|]. apply minus_le, npow_pos, inv_Sn_pos. }
  (* 2 2^-m <= eps *)
  assert (Em : npow (inv2 : R) m + npow inv2 m <= inject_Q eps).
  { rewrite !npow_inv2, <- Qplus. apply Qle.
    pose proof (two_pow_ceiling (2 / eps)) as T.
    assert (Pm : (1 # two_pow m <= 1 # two_pow (Z.to_nat (Qceiling (2 / eps))))%Q).
    { unfold m. clear. induction n as [|n IH]; [apply Qle_refl|]. cbn [Nat.add two_pow].
      eapply Qle_trans; [|exact IH]. unfold QArith_base.Qle. simpl. lia. }
    set (h := 1 # two_pow (Z.to_nat (Qceiling (2 / eps)))) in *.
    assert (Qeq (h * (2 / eps)) ((h + h) / eps)) by (field; lra).
    rewrite H in T. assert (Qeq (h + h) ((h + h) / eps * eps)) by (field; lra).
    assert ((h + h) / eps * eps <= 1 * eps)%Q by (apply Qmult_le_compat_r; lra). lra. }
  apply (le_trans _ ((abs (a - re (xn m)) + abs (b - im (xn m))) + (abs (re (xn m) - re (xn n)) + abs (im (xn m) - im (xn n))))).
  - setoid_replace (a + - re (xn n)) with ((a - re (xn m)) + (re (xn m) - re (xn n))) by ring.
    setoid_replace (b + - im (xn n)) with ((b - im (xn m)) + (im (xn m) - im (xn n))) by ring.
    eapply le_trans; [apply le_le_plus_le; apply abs_triangle|].
    setoid_replace ((abs (a - re (xn m)) + abs (re (xn m) - re (xn n))) + (abs (b - im (xn m)) + abs (im (xn m) - im (xn n))))
      with ((abs (a - re (xn m)) + abs (b - im (xn m))) + (abs (re (xn m) - re (xn n)) + abs (im (xn m) - im (xn n)))) by ring.
    apply le_refl.
  - rewrite addC. apply le_le_plus_le; [exact Tr|].
    eapply le_trans; [|exact Em]. apply le_le_plus_le; [apply A|apply B].
Defined.
End Complex.
