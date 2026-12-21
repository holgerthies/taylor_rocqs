(* The series of a Taylor homomorphism at a time t.
   The time t is an element of a normed algebra K over which the normed algebra E is a
   module with k (x y) = (k x) y (AlgebraModule), e.g. K = R by scalar multiplication or
   K = E by multiplication.
   For a univariate Hurwitz series f over E, tterm f t n = t^n f_n / n! are the terms of
   f at t.  Sums of Hurwitz series give sums of terms, and the Hurwitz
   product gives the Cauchy product of the terms (the Leibniz rule).  Hence for every
   semiring homomorphism tau : P -> H[nat, E], such as the Taylor map of a derivation,
   the relation  taylor_conv tau t g v  (the terms of tau(g) at t form a geometric series
   with limit v, seriesproduct.v) is closed under sums and products. *)
From Stdlib Require Import QArith Qminmax ZArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import algebra archimedean combinatorics indexset multiindex hurwitz.
Require Import normedspace normedalgebra realpowers derivative psderivative seriesproduct formalsolution.

Section TaylorSeries.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.

Lemma invfact_binomial n k : (k <= n)%nat -> ![n] * ntimes (binomial n k) 1 == ![k] * ![n - k].
Proof.
  intros Hk.
  assert (E : ntimes (binomial n k) 1 * factorial k * factorial (n - k) == (factorial n : R)).
  { rewrite <- ntimes_embed, !factorial_fact, <- !nat_mult_compat, binomial_fact by exact Hk; reflexivity. }
  pose proof (fact_invfact n) as Fn; pose proof (fact_invfact k) as Fk; pose proof (fact_invfact (n - k)) as Fnk.
  setoid_replace (![n] * ntimes (binomial n k) 1)
    with (![n] * (ntimes (binomial n k) 1 * factorial k * factorial (n - k)) * (![k] * ![n - k])).
  - rewrite E. setoid_replace (![n] * factorial n : R) with (1 : R) by (rewrite mulC; exact Fn). ring.
  - setoid_replace (![n] * (ntimes (binomial n k) 1 * factorial k * factorial (n - k)) * (![k] * ![n - k]))
      with (![n] * ntimes (binomial n k) 1 * (factorial k * ![k]) * (factorial (n - k) * ![n - k])) by ring.
    rewrite Fk, Fnk. ring.
Qed.

Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K} `{K_act : !NormedModule (CR := CR) K E}
  `{!AlgebraModule K E}.

(* the terms t^n f_n / n! of a univariate series f at t *)
Definition tterm (f : H[nat, E]) (t : K) n : E := vscale ![n] (act_pow t n (f n)).

Lemma sum_vsum (f : nat -> E) N : sum f N == vsum f N.
Proof.
  induction N as [|N IH]; [apply alg_zero|]. rewrite sum_S, vsum_S, IH, alg_add. reflexivity.
Qed.

Lemma tterm_proper (f g : H[nat, E]) t n : f == g -> tterm f t n == tterm g t n.
Proof. intros Hfg. unfold tterm. rewrite (Hfg n). reflexivity. Qed.

Lemma tterm_proper_t (c : H[nat, E]) (t t' : K) n : t == t' -> tterm c t n == tterm c t' n.
Proof. intros Et. unfold tterm. rewrite (act_pow_proper_k _ _ n _ Et). reflexivity. Qed.

Lemma tterm_add (f g : H[nat, E]) (t : K) n : tterm (f + g) t n == vadd (tterm f t n) (tterm g t n).
Proof.
  unfold tterm. change ((f + g) n) with (f n + g n). rewrite alg_add, act_pow_vadd, vscale_addr. reflexivity.
Qed.

Lemma tterm_const (e : E) (t : K) n :
  tterm (fun m => match m with O => e | S _ => 0 end) t n == match n with O => e | S _ => vzero end.
Proof.
  unfold tterm. destruct n.
  - cbn [act_pow]. change (![0]) with (1 : R). apply vscale1.
  - rewrite alg_zero, act_pow_vzero. apply vscale_vzero.
Qed.

(* |t^n f_n / n!| <= |t|^n |f_n| / n! *)
Lemma tterm_norm (f : H[nat, E]) (t : K) n : `|tterm f t n| <= npow (`|t|) n * ![n] * `|f n|.
Proof.
  unfold tterm. rewrite norm_scale, (abs_pos ![n]) by apply invfact_pos.
  setoid_replace (npow (`|t|) n * ![n] * `|f n|) with (![n] * (npow (`|t|) n * `|f n|)) by ring.
  apply mul_le_compat_pos; [apply invfact_pos|]. apply act_pow_bound; [apply norm_nonneg|apply le_refl].
Qed.

(* the Leibniz rule: t^n / n! times the Hurwitz product is the Cauchy product of the terms *)
Lemma tterm_mul (f g : H[nat, E]) (t : K) n :
  tterm (hurwitz_mul f g) t n == cprod (tterm f t) (tterm g t) n.
Proof.
  unfold tterm, cprod, hurwitz_mul. rewrite nat_splits_eq, nat_wsum, sum_vsum, act_pow_vsum, <- vsum_scale.
  apply vsum_ext; intros k Hk.
  rewrite ntimes_vscale, act_pow_vscale, <- vscale_mul.
  assert (Pn : act_pow t n (mul (f k) (g (n - k)%nat))
               == act_pow t (k + (n - k)) (mul (f k) (g (n - k)%nat)))
    by (replace (k + (n - k))%nat with n by lia; reflexivity).
  rewrite Pn, act_pow_mul2, alg_scale_mul, mul_vscale_r, <- vscale_mul.
  apply vscale_proper; [|reflexivity].
  exact (invfact_binomial n k ltac:(lia)).
Qed.

(* real times: t^n f_n / n! by scalar multiplication *)
End TaylorSeries.

Section RealTime.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingT: (ComRingTheory (A := R)).
Local Open Scope algebra_scope.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.

Lemma tterm_real (f : H[nat, E]) (t : R) n :
  tterm (K_act := scalar_module) f t n == vscale (npow t n * ![n]) (f n).
Proof. unfold tterm. rewrite act_pow_real, <- vscale_mul. apply vscale_proper; [ring|reflexivity]. Qed.
End RealTime.

Section TaylorConv.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.

(* the terms of tau(g) at t form a geometric series with limit v *)
Section Conv.
Context {P : Type} `{P_semiRing : SemiRing (A := P)}.
Context (tau : P -> H[nat, E]) `{tau_hom : !SemiRingHom tau}.
Variable t : Time.

Definition taylor_conv (g : P) (v : E) := exists K q, geo_series (tterm (tau g) t) K q v.

Lemma taylor_conv_proper g h v w : g == h -> v == w -> taylor_conv g v -> taylor_conv h w.
Proof.
  intros Eg Ev [K [q G]]. exists K, q. refine (geo_ext _ _ _ _ _ _ _ Ev G).
  intros n. apply tterm_proper. apply hom_proper, Eg.
Qed.

Lemma taylor_conv_const g e : (forall n, tau g n == match n with O => e | S _ => 0 end) -> taylor_conv g e.
Proof.
  intros Hg. exists (`|e|), (Qmake 1 2).
  refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (geo_const e (Qmake 1 2) ltac:(discriminate) ltac:(reflexivity))).
  intros n. rewrite <- (tterm_const e t). symmetry. apply tterm_proper. intros m. apply Hg.
Qed.

(* bring two geometric series to a common ratio *)
Lemma geo_common a b K1 K2 q1 q2 va vb : geo_series a K1 q1 va -> geo_series b K2 q2 vb ->
  geo_series a K1 (Qmax q1 q2) va /\ geo_series b K2 (Qmax q1 q2) vb.
Proof.
  intros G1 G2. pose proof G1 as [_ [A1 _]]. pose proof G2 as [_ [B1 _]].
  assert (M1 : (Qmax q1 q2 < 1)%Q) by (apply Q.max_lub_lt; auto).
  split; [apply (geo_weaken _ _ q1)|apply (geo_weaken _ _ q2)]; auto; [apply Q.le_max_l|apply Q.le_max_r].
Qed.

Lemma taylor_conv_add g h v w : taylor_conv g v -> taylor_conv h w -> taylor_conv (g + h) (vadd v w).
Proof.
  intros [K1 [q1 G1]] [K2 [q2 G2]]. destruct (geo_common _ _ _ _ _ _ _ _ G1 G2) as [G1' G2'].
  eexists; eexists. refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (geo_add _ _ _ _ _ _ _ G1' G2')).
  intros n. rewrite <- tterm_add. apply tterm_proper. symmetry. apply hom_add.
Qed.

Lemma taylor_conv_mul g h v w : taylor_conv g v -> taylor_conv h w -> taylor_conv (g * h) (mul v w).
Proof.
  intros [K1 [q1 G1]] [K2 [q2 G2]]. destruct (geo_common _ _ _ _ _ _ _ _ G1 G2) as [G1' G2'].
  eexists; eexists. refine (geo_ext _ _ _ _ _ _ _ (reflexivity _) (geo_mul _ _ _ _ _ _ _ G1' G2')).
  intros n. rewrite <- tterm_mul. apply tterm_proper. symmetry. exact (hom_mul g h).
Qed.

Lemma taylor_conv_converges g v : taylor_conv g v -> vconverges_to (vsum (tterm (tau g) t)) v.
Proof. intros [K [q G]]. exact (geo_converges _ _ _ _ G). Qed.
End Conv.
End TaylorConv.
