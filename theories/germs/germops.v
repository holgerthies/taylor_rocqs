(* Evaluation of germs commutes with addition, multiplication and composition.
   Germs over a complete normed algebra E are evaluated at points x : K^d, where E is a
   normed module over the normed algebra K with k (x y) = (k x) y (AlgebraModule).  The block of degree n of g at x is
   the n-th term at time 1 of the composition of g with the linear series a_i s, where
   a_i = x_i 1 (germ_block_hcomp).  Since composition is a semiring homomorphism, the
   series of sums and products of germs are sums and Cauchy products of series, which
   gives (f + g)(x) = f(x) + g(x) and (f g)(x) = f(x) g(x).  For univariate inner germs
   y_j with y_j(0) = 0, the composition evaluates as (g o y)(t) = g(y_1(t), ..., y_d(t))
   (germcomp.v). *)
From Stdlib Require Import ZArith QArith Psatz List Arith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import polyivp qpower algebra archimedean combinatorics tuple multiindex indexset hurwitz.
Require Import normedspace normedalgebra germ germeval psderivative seriesproduct taylorseries.
Require Import formalsolution hurwitzivp hurwitzcomp germcomp realpowers qpower seriesproduct intervalproj derivative.
Import ListNotations.

Local Open Scope algebra_scope.

(* composition with linear inner series a_i s *)
Section LinearComposition.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingL: (ComRingTheory (A := R)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERingL : (ComSemiRingTheory (A := E)).
Context {d : nat}.
Local Abbreviation P := H[multi_index d, E].
Local Abbreviation T := H[nat, E].
Add Ring PRingL : (ComSemiRingTheory (A := P)).
Add Ring TRingL : (ComSemiRingTheory (A := T)).

(* the series c s *)
Definition lin (c : E) : T := fun n => match n with 1%nat => c | _ => 0 end.

Lemma binomial_1 n : binomial n 1 = n.
Proof. induction n as [|n IH]; [reflexivity|]. simpl. rewrite IH. destruct n; reflexivity. Qed.

Lemma sum_single (f : nat -> E) M j : (j < M)%nat -> (forall k, (k < M)%nat -> k <> j -> f k == 0) -> sum f M == f j.
Proof.
  induction M as [|M IH]; intros Hj Hf; [lia|]. rewrite sum_S.
  destruct (Nat.eq_dec j M) as [->|Ne].
  - rewrite (sum_zero f M) by (intros k Hk; apply Hf; lia). ring.
  - rewrite IH by (lia || (intros; apply Hf; lia)). rewrite (Hf M) by lia. ring.
Qed.

Lemma lin_mul_0 c (S : T) : (lin c * S) 0%nat == 0.
Proof.
  rewrite hurwitz_mul_nat. apply sum_zero. intros k Hk.
  replace k with 0%nat by lia. transitivity (ntimes (binomial 0 0) (0 : E)); [apply ntimes_proper; simpl; ring|apply ntimes_zero].
Qed.

Lemma lin_mul_S c (S : T) n : (lin c * S) (Datatypes.S n) == ntimes (Datatypes.S n) (c * S n).
Proof.
  rewrite hurwitz_mul_nat.
  rewrite (sum_single _ _ 1); [| lia |].
  2: { intros k Hk Nk. destruct k as [|[|k]]; [|lia|];
       [transitivity (ntimes (binomial (Datatypes.S n) 0) (0 : E))|transitivity (ntimes (binomial (Datatypes.S n) (Datatypes.S (Datatypes.S k))) (0 : E))];
       (apply ntimes_proper; simpl; ring) || apply ntimes_zero. }
  rewrite binomial_1. simpl lin. replace (Datatypes.S n - 1)%nat with n by lia. reflexivity.
Qed.

Variable a : nat -> E.
Local Abbreviation y := (fun i => lin (a i)).

(* the value e a^b / b! of a monomial at a, a acting by multiplication *)
Definition lin_mval (b : multi_index d) (e : E) : E := vscale (inv_idx_fact b) (act_mono d a b e).

Lemma invfact_ntimes_S n : ![Datatypes.S n] * ntimes (Datatypes.S n) (1 : R) == ![n].
Proof.
  pose proof (ntimes_invfact n (1 : R)) as NI. rewrite !mul1 in NI. rewrite <- NI.
  rewrite !ntimes_spec. ring.
Qed.

(* the n-th coefficient of e x^b / b! o y, divided by n!, is e a^b / b! if n = |b| *)
Lemma hcomp_lin_mono b : forall e n,
  vscale ![n] (hcomp y (mono b e) n) == if Nat.eqb n (mi_degree d b) then lin_mval b e else vzero.
Proof.
  remember (mi_degree d b) as m eqn:Hm. revert b Hm.
  induction m as [|m IH]; intros b Hm e n.
  - assert (b = mi0 d) as -> by (apply mi_degree0_eq; symmetry; exact Hm).
    rewrite (hcomp_mono0 y e n). unfold mono. destruct n as [|n].
    + destruct (idx_eq_dec _ _) as [_|C]; [|contradiction C; reflexivity]. simpl Nat.eqb.
      unfold lin_mval. change (mi0 d) with (idx0 (J := multi_index d)). rewrite inv_idx_fact0, act_mono_zero.
      change (![0]) with (1 : R). rewrite !vscale1. reflexivity.
    + destruct (idx_eq_dec _ _) as [C|_]; [discriminate C|]. simpl Nat.eqb. rewrite alg_zero. apply vscale_vzero.
  - destruct (mi_pred d b ltac:(lia)) as [i [c [Hi ->]]].
    rewrite mi_degree_add_unit in Hm by exact Hi. assert (Hc : mi_degree d c = m) by lia.
    set (inv := inject_Q (/ inject_Z (Z.of_nat (Datatypes.S (idx_coord (J := multi_index d) i c)))) : R).
    assert (Ec : hcomp y (mono (mi_add d c (mi_unit d i)) e) == y i * hcomp y (mono c (vscale inv e))).
    { rewrite (hcomp_proper y _ _ (mono_split c i e Hi)), (hom_mul (f := hcomp y)).
      rewrite (hcomp_var y i Hi (reflexivity _)). reflexivity. }
    rewrite (Ec n). destruct n as [|n].
    + rewrite lin_mul_0, alg_zero, vscale_vzero. reflexivity.
    + rewrite lin_mul_S, ntimes_vscale, <- vscale_mul, invfact_ntimes_S, <- mul_vscale_r.
      rewrite (IH c (eq_sym Hc) (vscale inv e) n). cbn [Nat.eqb].
      destruct (Nat.eqb n m); [|apply mul_vzero_r].
      unfold lin_mval. rewrite act_mono_add_unit by exact Hi.
      rewrite inv_idx_fact_add_unit by exact Hi. fold inv.
      rewrite (act_mono_scale d _ c inv e), !mul_vscale_r, <- !vscale_mul. apply vscale_proper; [ring|reflexivity].
Qed.

Lemma vsum_list_ext_in {X} (f g : X -> E) l : (forall x, In x l -> f x == g x) -> vsum_list f l == vsum_list g l.
Proof.
  induction l as [|x l IH]; intros Hfg; [reflexivity|]. simpl.
  rewrite (Hfg x (or_introl eq_refl)), IH by (intros z Hz; apply Hfg; right; exact Hz). reflexivity.
Qed.

Lemma vsum_list_zero_in {X} (f : X -> E) l : (forall x, In x l -> f x == vzero) -> vsum_list f l == vzero.
Proof.
  induction l as [|x l IH]; intros Hf; [reflexivity|]. simpl.
  rewrite (Hf x (or_introl eq_refl)), IH by (intros z Hz; apply Hf; right; exact Hz). apply vadd0.
Qed.

Lemma asum_app {X} (h : X -> E) l1 l2 : asum h (l1 ++ l2) == asum h l1 + asum h l2.
Proof. induction l1 as [|x l IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma vscale_asum {X} (c : R) (h : X -> E) l : vscale c (asum h l) == vsum_list (fun x => vscale c (h x)) l.
Proof.
  induction l as [|x l IH]; simpl; [rewrite alg_zero; apply vscale_vzero|].
  rewrite alg_add, vscale_addr, IH. reflexivity.
Qed.

(* the n-th coefficient of g o y, divided by n!, is the block of degree n of g at a *)
Lemma hcomp_lin_coeff (g : P) n :
  vscale ![n] (hcomp y g n) == vsum_list (fun b => lin_mval b (g b)) (of_degree (J := multi_index d) n).
Proof.
  assert (S1 : hcomp y g n == hcomp y (trunc g (low_indices (S n))) n + hcomp y (high_part g (S n)) n).
  { rewrite (hcomp_proper y _ _ (split_coeffs g (S n)) n). exact (hcomp_add y _ _ n). }
  assert (Z : hcomp y (high_part g (S n)) n == 0).
  { unfold hcomp. apply msum_zero; intros b. unfold high_part.
    destruct (Nat.ltb (mi_degree d b) (S n)) eqn:Lt; [ring|].
    apply Nat.ltb_ge in Lt. rewrite mdpow_low by lia. ring. }
  assert (Tr : forall l, hcomp y (trunc g l) n == asum (fun b => hcomp y (mono b (g b)) n) l).
  { induction l as [|b l IH]; [exact (hcomp_zero y n)|].
    transitivity (hcomp y (mono b (g b)) n + hcomp y (trunc g l) n); [exact (hcomp_add y _ _ n)|].
    simpl asum. rewrite IH. reflexivity. }
  assert (L : low_indices (S n) = low_indices n ++ of_degree (J := multi_index d) n).
  { unfold low_indices. rewrite seq_S, flat_map_app. simpl. rewrite app_nil_r. reflexivity. }
  rewrite S1, Z, Tr, L, asum_app, add0, alg_add, vscale_addr, !vscale_asum.
  rewrite (vsum_list_zero_in _ (low_indices n)), vadd0_l.
  - apply vsum_list_ext_in. intros b Hb. apply of_degree_spec in Hb.
    rewrite hcomp_lin_mono. cbn [degree multi_index_IndexSet to_mi] in Hb.
    replace (Nat.eqb n (mi_degree d b)) with true by (symmetry; apply Nat.eqb_eq; rewrite <- Hb; reflexivity). reflexivity.
  - intros b Hb. apply in_low_indices in Hb. rewrite hcomp_lin_mono.
    replace (Nat.eqb n (mi_degree d b)) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.
End LinearComposition.

Section EvalOps.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingO: (ComRingTheory (A := R)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.
Add Ring ERingO : (ComSemiRingTheory (A := E)).

(* limits are unique *)
Lemma vconverges_unique (u : nat -> E) v w : vconverges_to u v -> vconverges_to u w -> v == w.
Proof.
  intros Hv Hw. apply vsub_eq. apply le_closed. intros eps He.
  assert (He2 : (0 < eps / 2)%Q) by (apply Qlt_shift_div_l; [reflexivity|rewrite Qmult_0_l; exact He]).
  destruct (Hv _ He2) as [N1 H1]. destruct (Hw _ He2) as [N2 H2].
  specialize (H1 (N1 + N2)%nat ltac:(lia)). specialize (H2 (N1 + N2)%nat ltac:(lia)).
  apply (le_trans _ _ _ (norm_vsub_triangle v (u (N1 + N2)%nat) w)).
  apply (le_trans _ (inject_Q (eps / 2) + inject_Q (eps / 2))).
  { apply le_le_plus_le; [exact H1|rewrite norm_vsub_sym; exact H2]. }
  rewrite <- archimedean.Qplus. setoid_replace (0 + inject_Q eps) with (inject_Q eps : R) by ring.
  apply archimedean.Qle. apply Qle_lteq. right. field.
Qed.

Lemma taylor_conv_unique {P : Type} `{SemiRing (A := P)} (tau : P -> H[nat, E]) `{!SemiRingHom tau}
  {Time : Type} `{NormedAlgebra (CR := CR) Time} `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}
  (t : Time) g v w : taylor_conv tau t g v -> taylor_conv tau t g w -> v == w.
Proof.
  intros Cv Cw. apply (vconverges_unique (vsum (tterm (tau g) t))); apply taylor_conv_converges; assumption.
Qed.

(* M 2^-N becomes small *)
Lemma inv2_small (M eps : Q) : (0 <= M)%Q -> (0 < eps)%Q ->
  exists N0, forall N, (N0 <= N)%nat -> npow inv2 N * inject_Q M <= (inject_Q eps : R).
Proof.
  intros M0 He. destruct (geo_small M (Qmake 1 2) eps M0 ltac:(discriminate) ltac:(reflexivity) He) as [N0 HN].
  exists N0. intros N HN'.
  rewrite npow_inv2_qhalf, <- archimedean.Qmult. apply archimedean.Qle.
  apply (Qle_trans _ (M * (qpow (Qmake 1 2) N * cq (Qmake 1 2)))); [|apply HN, HN'].
  rewrite qhalf_qpow. pose proof (cq_ge1 (Qmake 1 2) ltac:(discriminate) ltac:(reflexivity)) as C1.
  pose proof (qpow_nonneg (Qmake 1 2) N ltac:(discriminate)) as P0.
  set (a := qpow (Qmake 1 2) N) in *. set (b := cq (Qmake 1 2)) in *. clearbody a b.
  assert (AK : (0 <= a * M)%Q) by (apply Qmult_le_0_compat; assumption). nra.
Qed.

(* the partial sums of a germ converge to its value *)
Lemma germ_partial_converges {J : Type} `{IndexSet J} (g : germ (J := J) (E := E)) (x : K ^ idx_dim) Hx :
  vconverges_to (germ_partial g x) (germ_eval g x Hx).
Proof.
  intros eps He. destruct (inv2_small (germ_bound g) eps (germ_bound_nonneg g) He) as [N0 HN].
  exists N0. intros N HN'. apply (le_trans _ _ _ (germ_eval_spec g x Hx N)). apply HN, HN'.
Qed.

(* the value of a univariate germ depends only on the time, not on the proof of the bound *)
Lemma germ_eval_time_proper (g : germ (J := nat) (E := E)) (t1 t2 : K) H1 H2 :
  t1 == t2 -> germ_eval g (time_point t1) H1 == germ_eval g (time_point t2) H2.
Proof.
  intros Et. apply (vconverges_unique (vsum (tterm (germ_coeffs g) t1))).
  - intros eps He. destruct (germ_partial_converges g _ H1 eps He) as [N0 HN]. exists N0. intros N HN'.
    rewrite <- germ_partial_tterm. apply HN, HN'.
  - intros eps He. destruct (germ_partial_converges g _ H2 eps He) as [N0 HN]. exists N0. intros N HN'.
    rewrite (vsum_ext _ (tterm (germ_coeffs g) t2)) by (intros n _; apply tterm_proper_t, Et).
    rewrite <- germ_partial_tterm. apply HN, HN'.
Qed.

(* the action of x is multiplication by the coordinates a_i = x_i 1 *)
Lemma act_pow_alg (k : K) n x : act_pow k n x == act_pow (NormedModule0 := algebra_module) (act k 1) n x.
Proof.
  induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH, (act_mul_one k). reflexivity.
Qed.

Lemma act_mono_alg dd (f : nat -> K) (b : multi_index dd) x :
  act_mono dd f b x == act_mono (NormedModule0 := algebra_module) dd (fun i => act (f i) 1) b x.
Proof.
  revert f; induction dd as [|dd IH]; intros f; simpl; [reflexivity|].
  rewrite act_pow_alg. apply act_pow_proper. apply IH.
Qed.

Context {d : nat}.
Local Abbreviation G := (germ (J := multi_index d) (E := E)).

Definition coord_values (x : K ^ d) (i : nat) : E := act (tuple_nth i x vzero) 1.
Local Abbreviation lin_comp x := (hcomp (fun i => lin (coord_values x i))).

(* the block of degree n of g at x is the n-th term at time 1 of g o (a s) *)
Lemma germ_block_hcomp (g : G) x n : germ_block g x n == vscale ![n] (lin_comp x (germ_coeffs g) n).
Proof.
  rewrite (hcomp_lin_coeff (coord_values x)). unfold germ_block. apply vsum_list_ext_in. intros b _.
  unfold germ_term, lin_mval. cbn [to_mi multi_index_IndexSet idx_dim]. rewrite act_mono_alg. reflexivity.
Qed.

(* the value of g at x is the value at time 1 of g o (a s) *)
Theorem germ_eval_conv (g : G) x Hx : taylor_conv (lin_comp x) (1 : R) (germ_coeffs g) (germ_eval g x Hx).
Proof.
  pose proof (germ_bound_nonneg g) as M0.
  assert (Tm : forall n, tterm (lin_comp x (germ_coeffs g)) (1 : R) n == germ_block g x n).
  { intros n. rewrite tterm_real, germ_block_hcomp, (npow_one (A := R)). apply vscale_proper; [ring|reflexivity]. }
  exists (inject_Q (germ_bound g)), (Qmake 1 2).
  apply geo_of_limit; [discriminate|reflexivity|rewrite <- Q0; apply archimedean.Qle, M0| |].
  - intros n. rewrite Tm. unfold germ_block.
    eapply le_trans; [apply (fun Hr Hx' => germ_terms_bound (germ_coeffs g) (germ_radius g) _ _ n Hr Hx'); [apply germ_radius_nonneg|exact Hx|]|].
    + intros b Hb. apply of_degree_spec in Hb. lia.
    + rewrite npow_inv2_qhalf, (iq_eq _ _ (qhalf_qpow n)), (mulC (inject_Q (germ_bound g))).
      apply mul_le_compat_pos; [rewrite <- Q0; apply archimedean.Qle, qpow_nonneg; discriminate|].
      apply germ_l1, of_degree_nodup.
  - intros eps He. destruct (germ_partial_converges g x Hx eps He) as [N0 HN]. exists N0. intros N HN'.
    unfold vsum. rewrite (vsum_list_ext_in _ (germ_block g x)) by (intros; apply Tm). apply HN, HN'.
Qed.

(* evaluation commutes with addition *)
Theorem germ_eval_add (f g : G) (x : K ^ d) Hf Hg Hfg :
  germ_eval (germ_add f g) x Hfg == vadd (germ_eval f x Hf) (germ_eval g x Hg).
Proof.
  apply (taylor_conv_unique (lin_comp x) (1 : R) (germ_coeffs f + germ_coeffs g)).
  - apply (taylor_conv_proper (lin_comp x) (1 : R) (germ_coeffs (germ_add f g)) _ (germ_eval (germ_add f g) x Hfg)); [|reflexivity|apply germ_eval_conv].
    intros b. change (vadd (germ_coeffs f b) (germ_coeffs g b) == germ_coeffs f b + germ_coeffs g b).
    symmetry. apply alg_add.
  - apply taylor_conv_add; (apply germ_eval_conv || apply hcomp_hom).
Qed.

(* evaluation commutes with multiplication *)
Theorem germ_eval_mul (f g : G) (x : K ^ d) Hf Hg Hfg :
  germ_eval (germ_mul f g) x Hfg == mul (germ_eval f x Hf) (germ_eval g x Hg).
Proof.
  apply (taylor_conv_unique (lin_comp x) (1 : R) (germ_coeffs f * germ_coeffs g)).
  - apply (taylor_conv_proper (lin_comp x) (1 : R) (germ_coeffs (germ_mul f g)) _ (germ_eval (germ_mul f g) x Hfg)); [reflexivity|reflexivity|apply germ_eval_conv].
  - apply taylor_conv_mul; (apply germ_eval_conv || apply hcomp_hom).
Qed.
End EvalOps.

(* composition of germs: g o y for univariate germs y_j with y_j(0) = 0 *)
Section CompositionOps.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {Time : Type} `{Time_alg : NormedAlgebra (CR := CR) Time}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{T_act : !NormedModule (CR := CR) Time E} `{!AlgebraModule Time E}.
Context {d : nat}.

(* the inner series y_j are bounded by m on radius s, and m is at most half the radius of g *)
Variables (g : germ (J := multi_index d) (E := E)) (y : nat -> H[nat, E]) (s m : Q).
Hypothesis Hs : (0 < s)%Q.
Hypothesis Hm : (0 <= m)%Q.
Hypothesis Hy0 : forall j, (j < d)%nat -> y j 0%nat == 0.
Hypothesis Hy : forall j, (j < d)%nat -> l1_bounded (y j) s m.
Hypothesis Hmr : (m <= germ_radius g / 2)%Q.

Lemma half_le_radius : (m <= germ_radius g)%Q.
Proof.
  pose proof (germ_radius_nonneg g) as R0. apply (Qle_trans _ _ _ Hmr).
  apply Qle_shift_div_r; [reflexivity|]. destruct (germ_radius g) as [a b].
  unfold QArith_base.Qle in *. simpl in *. nia.
Qed.

Definition germ_comp : germ (J := nat) (E := E) :=
  time_germ (hcomp (d := d) y (germ_coeffs g)) s (germ_bound g) Hs
    (comp_l1_bounded y s m (Qlt_le_weak _ _ Hs) Hm Hy0 Hy (germ_coeffs g) (germ_radius g) (germ_bound g)
       half_le_radius (germ_l1 g)).

(* evaluation commutes with composition: (g o y)(t) = g(y_1(t), ..., y_d(t)) *)
Theorem germ_eval_comp (t : Time) Ht (v : E ^ d) Hv :
  (forall j (Hj : (j < d)%nat) Hyt, tuple_nth j v vzero == germ_eval (time_germ (y j) s m Hs (Hy j Hj)) (time_point t) Hyt) ->
  germ_eval germ_comp (time_point t) Ht == germ_eval g v Hv.
Proof.
  intros Ev.
  assert (Ht' : `|t| <= inject_Q (Qmake 1 2 * s)).
  { specialize (Ht 0%nat ltac:(cbn; lia)). unfold time_point in Ht. cbn [idx_dim nat_IndexSet] in Ht. rewrite tuple_nth_cons_hd in Ht.
    rewrite (iq_eq _ (germ_radius germ_comp / 2)); [exact Ht|]. cbn [germ_comp time_germ germ_radius]. field. }
  apply (vconverges_unique (vsum (tterm (hcomp (d := d) y (germ_coeffs g)) t))).
  - intros eps He. destruct (germ_partial_converges germ_comp (time_point t) Ht eps He) as [N0 HN].
    exists N0. intros N HN'. change (hcomp (d := d) y (germ_coeffs g)) with (germ_coeffs germ_comp).
    rewrite <- germ_partial_tterm. apply HN, HN'.
  - apply (comp_eval y s m (Qlt_le_weak _ _ Hs) Hm Hy0 Hy t Ht' v); [|exact Hmr].
    intros j Hj. refine (geo_ext _ _ _ _ _ _ (fun n => reflexivity _) (symmetry (Ev j Hj Ht)) _).
    apply time_germ_geo; [discriminate|apply Qle_refl|exact Ht'].
Qed.
End CompositionOps.

(* Evaluation commutes with the derivative.  If f' is a germ of D f whose radius s is at most
   the radius of f, then every function F with F(t) = f(t) for |t| <= s/2 has the derivative
   t |-> f'(t) on the ball |t| <= s/2 of the normed algebra K, for any extension of f'(t)
   (germ_eval_derivative_on).  Real times act by scalar multiplication; time_eval g is
   t |-> g(t) for |t| <= r / 2, r the radius of g (outside, t is projected onto the ball), and
   germ_eval_derivative is the case K = R on [-s/2, s/2]. *)
Section EvalDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRingD: (ComRingTheory (A := R)).
Context {K : Type} `{K_alg : NormedAlgebra (CR := CR) K}.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context `{K_act : !NormedModule (CR := CR) K E} `{!AlgebraModule K E}.
Local Abbreviation G := (germ (J := nat) (E := E)).

Lemma half_radius_nonneg (g : G) : (0 <= germ_radius g / 2)%Q.
Proof. pose proof (germ_radius_pos g). apply Qle_shift_div_l; lra. Qed.

(* the partial sums of the series at t, as a power series in t *)
Lemma eval_series (g : G) (t : K) Hx :
  vconverges_to (vps_sum (fun n => vscale ![n] (germ_coeffs g n)) t) (germ_eval g (time_point t) Hx).
Proof.
  intros eps He. destruct (germ_partial_converges g _ Hx eps He) as [N0 HN]. exists N0. intros N HNN.
  unfold vps_sum. rewrite (vsum_ext _ (tterm (germ_coeffs g) t)) by (intros n _; apply act_pow_vscale).
  rewrite <- germ_partial_tterm. apply HN, HNN.
Qed.

Theorem germ_eval_derivative_on (f f' : G) (F F' : K -> E) :
  (forall n, germ_coeffs f' n == germ_coeffs f (S n)) -> (germ_radius f' <= germ_radius f)%Q ->
  (forall t Hx, `|t| <= inject_Q (germ_radius f' / 2) -> F t == germ_eval f (time_point t) Hx) ->
  (forall t Hx, `|t| <= inject_Q (germ_radius f' / 2) -> F' t == germ_eval f' (time_point t) Hx) ->
  is_derivative_on (fun t => `|t| <= inject_Q (germ_radius f' / 2)) F F'.
Proof.
  intros Hd Hr HF HF'. set (r := germ_radius f) in *. set (s := germ_radius f') in *.
  pose proof (germ_radius_pos f) as Rp. fold r in Rp.
  assert (Rt' : ~ (r == 0)%Q) by (intro; lra).
  assert (Hsr : forall x : K, `|x| <= inject_Q (s / 2) -> `|x| <= inject_Q (r / 2)).
  { intros x Hx. apply (le_trans _ _ _ Hx). apply archimedean.Qle. unfold Qdiv. apply Qmult_le_compat_r; [exact Hr|discriminate]. }
  apply (ps_derivative (fun n => vscale ![n] (germ_coeffs f n)) (inject_Q (germ_bound f)) (inject_Q (/ r)) (inject_Q (s / 2))).
  - apply inject_Q_nonneg, germ_bound_nonneg.
  - apply inject_Q_nonneg, Qinv_le_0_compat. lra.
  - apply inject_Q_nonneg, half_radius_nonneg.
  - rewrite <- Q1, <- archimedean.Qplus, <- !archimedean.Qmult. apply archimedean.Qle.
    apply (Qle_trans _ (s / r)); [apply Qle_lteq; right; simpl; field; exact Rt'|].
    apply Qle_shift_div_r; [exact Rp|]. rewrite Qmult_1_l. exact Hr.
  - intros n. rewrite norm_scale, (abs_pos ![n]) by apply invfact_pos.
    pose proof (l1_bounded_coeff (germ_coeffs f) r (germ_bound f) n (germ_l1 f)) as C.
    unfold hurwitz_weight in C. rewrite nat_degree, nat_fact, Qpower_qpow in C.
    assert (W : inject_Q (qpow r n / inject_Z (Z.of_nat (fact n)))%Q == (inject_Q (qpow r n) * ![n] : R)).
    { rewrite invfact_Q, <- archimedean.Qmult. apply injectQ_proper.
      rewrite <- (Nat2Pos.id (fact n)) at 1 by apply fact_neq_0. rewrite positive_nat_Z. reflexivity. }
    rewrite W in C. rewrite npow_inject_qpow.
    assert (I1 : inject_Q (qpow (/ r) n) * inject_Q (qpow r n) == (1 : R)).
    { rewrite <- archimedean.Qmult, <- qpow_mul, <- Q1. apply injectQ_proper.
      rewrite (qpow_eq _ 1) by (field; exact Rt'). clear. induction n; simpl; [reflexivity|]. rewrite IHn. reflexivity. }
    setoid_replace (![n] * `|germ_coeffs f n|)
      with (inject_Q (qpow (/ r) n) * (`|germ_coeffs f n| * (inject_Q (qpow r n) * ![n])))
      by (setoid_replace (inject_Q (qpow (/ r) n) * (`|germ_coeffs f n| * (inject_Q (qpow r n) * ![n])))
            with ((inject_Q (qpow (/ r) n) * inject_Q (qpow r n)) * (![n] * `|germ_coeffs f n|)) by ring;
          rewrite I1; ring).
    rewrite (mulC (inject_Q (germ_bound f))).
    apply mul_le_compat_pos; [apply inject_Q_nonneg, qpow_nonneg, Qinv_le_0_compat; lra|exact C].
  - intros x Ix. exact Ix.
  - intros x Ix. pose proof (in_half_radius_time f x (Hsr x Ix)) as Hx.
    intros eps He. destruct (eval_series f x Hx eps He) as [N0 HN]. exists N0. intros N HNN.
    rewrite (HF x Hx Ix). apply HN, HNN.
  - intros x Ix. pose proof (in_half_radius_time f' x Ix) as Hx.
    intros eps He. destruct (eval_series f' x Hx eps He) as [N0 HN]. exists N0. intros N HNN.
    rewrite (HF' x Hx Ix). unfold vps_sum in *.
    rewrite (vsum_ext _ (fun n => act_pow x n (vscale ![n] (germ_coeffs f' n)))); [apply HN, HNN|].
    intros n _. unfold vps_deriv. apply act_pow_proper.
    rewrite (Hd n), <- !vscale_mul. apply vscale_proper; [|reflexivity].
    pose proof (ntimes_invfact n 1) as NI. rewrite ntimes_spec, !mul1 in NI.
    rewrite ntimes_spec, mul1. rewrite <- NI. ring.
Defined.
End EvalDerivative.

(* real times on an interval *)
Section RealEvalDerivative.
Context `{CR : ConstructiveReals}.
Local Notation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Local Abbreviation G := (germ (J := nat) (E := E)).

Definition time_eval (g : G) (t : R) : E :=
  germ_eval g (time_point (K := R) (sym_proj (inject_Q (germ_radius g / 2)) t))
    (in_half_radius_time (K := R) g _ (sym_proj_abs _ (inject_Q_nonneg _ (half_radius_nonneg g)) t)).

Lemma time_eval_id (g : G) t (Ht : abs t <= inject_Q (germ_radius g / 2)) Hx :
  time_eval g t == germ_eval g (time_point (K := R) t) Hx.
Proof. unfold time_eval. apply germ_eval_time_proper, sym_proj_id, abs_interval, Ht. Qed.

Theorem germ_eval_derivative (f f' : G) :
  (forall n, germ_coeffs f' n == germ_coeffs f (S n)) -> (germ_radius f' <= germ_radius f)%Q ->
  is_derivative (time_eval f) (time_eval f')
    (- inject_Q (germ_radius f' / 2)) (inject_Q (germ_radius f' / 2)).
Proof.
  intros Hd Hr.
  assert (Hsr : forall t, abs t <= inject_Q (germ_radius f' / 2) -> abs t <= inject_Q (germ_radius f / 2)).
  { intros t Ht. apply (le_trans _ _ _ Ht). apply archimedean.Qle. unfold Qdiv. apply Qmult_le_compat_r; [exact Hr|discriminate]. }
  refine (is_derivative_on_mono _ _ _ _ _ (germ_eval_derivative_on (K := R) f f' (time_eval f) (time_eval f') Hd Hr _ _)).
  - intros t It. apply abs_between; apply It.
  - intros t Hx Ht. apply (time_eval_id f t (Hsr t Ht)).
  - intros t Hx Ht. apply (time_eval_id f' t Ht).
Defined.
End RealEvalDerivative.
