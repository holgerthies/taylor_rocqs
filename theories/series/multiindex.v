(*
   Multi-indices, and index sets of power series

   Definitions:
     multi_index d == the multi-indices N^d as nested pairs
     mi_add, mi_degree, mi_fact, mi_unit == addition, degree, factorial and the unit
         vectors e_i
     mi_splits a == the decompositions a = b + c, each once, with the binomial
         coefficient C(a, b)
     mi_of_degree n == the multi-indices of degree n
     wsum l g == the sum of k * g(b, c) over the decompositions (b, c, k) in l
     IndexSet J == J is in bijection with N^d for some d (idx_dim); the operations
         idx_add, splits, degree, idx_fact, of_degree and idx_unit are those of N^d

   Instances:
     multi_index_IndexSet, nat_IndexSet == N^d itself, and nat as N^1

   Main results:
     splits_comm, splits_assoc : the laws of decompositions behind the laws of the
         product of Hurwitz series
     splits_add_unit : Pascal's rule, which gives the Leibniz rule
*)
From Stdlib Require Import ArithRing Psatz Arith List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import algebra.
Import ListNotations.

Open Scope algebra_scope.

Fixpoint wsum {A} `{RawRing (A:=A)} {J} (l : list (J * J * nat)) (g : J -> J -> A) : A :=
  match l with
  | [] => 0
  | (b, c, k) :: l' => ntimes k (g b c) + wsum l' g
  end.

Section WeightedSums.
Context `{SemiRing}.
Add Ring ARing : ComSemiRingTheory.

Lemma ntimes_add n m x : ntimes (n + m) x == ntimes n x + ntimes m x.
Proof. induction n; simpl; [ring | rewrite IHn; ring]. Qed.

Lemma ntimes_mul n m x : ntimes (n * m) x == ntimes n (ntimes m x).
Proof. induction n; simpl; [reflexivity | rewrite ntimes_add, IHn; reflexivity]. Qed.

Lemma ntimes_comm n m x : ntimes n (ntimes m x) == ntimes m (ntimes n x).
Proof. rewrite <- !ntimes_mul, Nat.mul_comm; reflexivity. Qed.

Lemma ntimes_mul_r n x y : ntimes n x * y == ntimes n (x * y).
Proof. rewrite (mulC x y), ntimes_mult; apply mulC. Qed.

Lemma ntimes_sum c (g : nat -> A) d : ntimes c (sum g d) == sum (fun i => ntimes c (g i)) d.
Proof.
  induction d; [apply ntimes_zero|].
  rewrite !sum_S, ntimes_plus, IHd; reflexivity.
Qed.

Lemma sum_swap (g : nat -> nat -> A) d1 d2 :
  sum (fun i => sum (fun j => g i j) d2) d1 == sum (fun j => sum (fun i => g i j) d1) d2.
Proof.
  induction d1.
  - symmetry; apply sum_zero; reflexivity.
  - rewrite sum_S, IHd1, sum_plus; apply sum_ext; intros; rewrite sum_S; reflexivity.
Qed.

Lemma sum_split (g : nat -> A) a b : sum g (a + b) == sum g a + sum (fun j => g (a + j)%nat) b.
Proof.
  induction b.
  - rewrite Nat.add_0_r; symmetry; apply add0.
  - rewrite Nat.add_succ_r, !sum_S, IHb; ring.
Qed.

Lemma wsum_ext {J} (l : list (J * J * nat)) g g' :
  (forall b c, g b c == g' b c) -> wsum l g == wsum l g'.
Proof.
  intros Hg; induction l as [|[[b c] k] l IH]; simpl; [reflexivity|].
  rewrite Hg, IH; reflexivity.
Qed.

Lemma wsum_zero {J} (l : list (J * J * nat)) g : (forall b c, g b c == 0) -> wsum l g == 0.
Proof.
  intros Hg; induction l as [|[[b c] k] l IH]; simpl; [reflexivity|].
  rewrite Hg, ntimes_zero, IH; ring.
Qed.

Lemma wsum_plus {J} (l : list (J * J * nat)) g g' :
  wsum l (fun b c => g b c + g' b c) == wsum l g + wsum l g'.
Proof.
  induction l as [|[[b c] k] l IH]; simpl; [ring|].
  rewrite ntimes_plus, IH; ring.
Qed.

Lemma wsum_mul_r {J} (l : list (J * J * nat)) g x : wsum l g * x == wsum l (fun b c => g b c * x).
Proof.
  induction l as [|[[b c] k] l IH]; simpl; [ring|].
  rewrite <- IH, <- ntimes_mul_r; ring.
Qed.

Lemma wsum_mul_l {J} (l : list (J * J * nat)) g x : x * wsum l g == wsum l (fun b c => x * g b c).
Proof.
  rewrite mulC, wsum_mul_r; apply wsum_ext; intros; apply mulC.
Qed.

Lemma wsum_ntimes {J} n (l : list (J * J * nat)) g :
  ntimes n (wsum l g) == wsum l (fun b c => ntimes n (g b c)).
Proof.
  induction l as [|[[b c] k] l IH]; simpl; [apply ntimes_zero|].
  rewrite ntimes_plus, IH, ntimes_comm; reflexivity.
Qed.

Lemma wsum_app {J} (l1 l2 : list (J * J * nat)) g : wsum (l1 ++ l2) g == wsum l1 g + wsum l2 g.
Proof.
  induction l1 as [|[[b c] k] l IH]; simpl; [ring|].
  rewrite IH; ring.
Qed.

Lemma wsum_swap {J J'} (l1 : list (J * J * nat)) (l2 : list (J' * J' * nat)) g :
  wsum l1 (fun b c => wsum l2 (fun b' c' => g b c b' c'))
  == wsum l2 (fun b' c' => wsum l1 (fun b c => g b c b' c')).
Proof.
  induction l1 as [|[[b c] k] l IH]; simpl.
  - symmetry; apply wsum_zero; reflexivity.
  - rewrite IH, wsum_ntimes, <- wsum_plus; reflexivity.
Qed.

Lemma wsum_map_seq {J} (h : nat -> J * J * nat) g s m :
  wsum (map h (seq s m)) g
  = fold_right add 0 (map (fun x => let '(b, c, k) := h x in ntimes k (g b c)) (seq s m)).
Proof.
  revert s; induction m; intros s; simpl; [reflexivity|].
  destruct (h s) as [[b c] k]; rewrite IHm; reflexivity.
Qed.
End WeightedSums.

(** * Binomial coefficients *)
Fixpoint binomial (n k : nat) : nat :=
  match k with
  | O => 1
  | S k' => match n with
           | O => 0
           | S n' => binomial n' k' + binomial n' k
           end
  end.

Section Binomial.
Open Scope nat_scope.

Lemma binomial_gt n k : n < k -> binomial n k = 0.
Proof.
  revert k; induction n; intros [|k] Hk; simpl; try lia.
  rewrite !IHn; lia.
Qed.

Lemma binomial_diag n : binomial n n = 1.
Proof. induction n; simpl; [reflexivity | rewrite IHn, binomial_gt; lia]. Qed.

Lemma binomial_fact n k : k <= n -> binomial n k * fact k * fact (n - k) = fact n.
Proof.
  revert k; induction n; intros [|k] Hk; try lia.
  - reflexivity.
  - rewrite Nat.sub_0_r; simpl; lia.
  - cbn [binomial].
    destruct (Nat.eq_dec k n) as [-> | Hne].
    + rewrite binomial_diag, binomial_gt, Nat.sub_diag by lia; simpl; lia.
    + pose proof (IHn k ltac:(lia)) as H1; pose proof (IHn (S k) ltac:(lia)) as H2.
      replace (S n - S k) with (S (n - S k)) by lia.
      replace (n - k) with (S (n - S k)) in H1 by lia.
      change (fact (S k)) with (S k * fact k) in *.
      change (fact (S (n - S k))) with (S (n - S k) * fact (n - S k)) in *.
      change (fact (S n)) with (S n * fact n).
      transitivity (S k * (binomial n k * fact k * (S (n - S k) * fact (n - S k)))
                    + S (n - S k) * (binomial n (S k) * (S k * fact k) * fact (n - S k)));
        [ring|].
      rewrite H1, H2; nia.
Qed.

Lemma binomial_unique n k x : k <= n -> x * fact k * fact (n - k) = fact n -> x = binomial n k.
Proof.
  intros Hk Hx; rewrite <- (binomial_fact n k Hk) in Hx.
  apply Nat.mul_cancel_r in Hx; [|apply fact_neq_0].
  apply Nat.mul_cancel_r in Hx; [exact Hx|apply fact_neq_0].
Qed.

Lemma binomial_symm n k : k <= n -> binomial n (n - k) = binomial n k.
Proof.
  intros Hk; symmetry; apply binomial_unique; [lia|].
  replace (n - (n - k)) with k by lia.
  rewrite <- (binomial_fact n k Hk); ring.
Qed.

Lemma binomial_trinomial n m k :
  k <= m -> m <= n -> binomial n m * binomial m k = binomial n k * binomial (n - k) (m - k).
Proof.
  intros Hkm Hmn.
  assert (Hp : fact k * fact (m - k) * fact (n - m) <> 0).
  { apply Nat.neq_mul_0; split; [apply Nat.neq_mul_0; split|]; apply fact_neq_0. }
  apply (Nat.mul_cancel_r _ _ _ Hp).
  transitivity (binomial n m * (binomial m k * fact k * fact (m - k)) * fact (n - m)); [ring|].
  rewrite binomial_fact, binomial_fact by lia.
  transitivity (binomial n k * fact k
                * (binomial (n - k) (m - k) * fact (m - k) * fact (n - k - (m - k))));
    [|replace (n - k - (m - k)) with (n - m) by lia; ring].
  rewrite binomial_fact by lia.
  rewrite binomial_fact by lia; reflexivity.
Qed.
End Binomial.

(** * Decompositions of natural numbers *)
Definition nat_splits (n : nat) : list (nat * nat * nat) :=
  map (fun k => (k, n - k, binomial n k)%nat) (seq 0 (S n)).

Section NatIndex.
Context `{SemiRing}.
Add Ring ARing : ComSemiRingTheory.

Lemma nat_wsum n (g : nat -> nat -> A) :
  wsum (nat_splits n) g = sum (fun k => ntimes (binomial n k) (g k (n - k)%nat)) (S n).
Proof. unfold nat_splits, sum; rewrite wsum_map_seq; reflexivity. Qed.

Lemma nat_splits_unit (f : nat -> A) n :
  wsum (nat_splits n) (fun b c => if Nat.eq_dec b 0 then f c else 0) == f n.
Proof.
  rewrite nat_wsum, (sum_single _ 0); [| lia |].
  - destruct (Nat.eq_dec 0 0); [|lia]; rewrite Nat.sub_0_r.
    replace (binomial n 0) with 1%nat by (destruct n; reflexivity); simpl; apply add0.
  - intros i _ Hi; destruct (Nat.eq_dec i 0); [lia|]; apply ntimes_zero.
Qed.

Lemma nat_splits_comm (f : nat -> nat -> A) n :
  wsum (nat_splits n) f == wsum (nat_splits n) (fun b c => f c b).
Proof.
  rewrite !nat_wsum, (sum_backwards _ (S n)); apply sum_ext; intros i Hi.
  replace (S n - S i)%nat with (n - i)%nat by lia.
  replace (n - (n - i))%nat with i by lia.
  rewrite binomial_symm by lia; reflexivity.
Qed.

Lemma nat_splits_assoc (f : nat -> nat -> nat -> A) n :
  wsum (nat_splits n) (fun d e => wsum (nat_splits d) (fun b c => f b c e))
  == wsum (nat_splits n) (fun b h => wsum (nat_splits h) (fun c e => f b c e)).
Proof.
  setoid_rewrite nat_wsum.
  set (T := fun m k => ntimes (binomial n m * binomial m k) (f k (m - k) (n - m))%nat).
  transitivity (sum (fun m => sum (fun k => T m k) (S n)) (S n)).
  { apply sum_ext; intros m Hm; rewrite nat_wsum, ntimes_sum.
    assert (Hz : forall k, (k >= S m)%nat -> T m k == 0)
      by (intros k Hk; unfold T; rewrite (binomial_gt m k), Nat.mul_0_r by lia; reflexivity).
    rewrite (sum_fin _ _ Hz (S n)) by lia.
    apply sum_ext; intros k Hk; unfold T; rewrite ntimes_mul; reflexivity. }
  rewrite sum_swap; apply sum_ext; intros k Hk; rewrite nat_wsum, ntimes_sum.
  replace (S n) with (k + S (n - k))%nat at 1 by lia.
  rewrite sum_split, (sum_zero _ k).
  - rewrite addC, add0; apply sum_ext; intros j Hj; unfold T.
    rewrite <- ntimes_mul, binomial_trinomial by lia.
    replace (k + j - k)%nat with j by lia.
    replace (n - (k + j))%nat with (n - k - j)%nat by lia; reflexivity.
  - intros m Hm; unfold T; rewrite (binomial_gt m k), Nat.mul_0_r by lia; reflexivity.
Qed.
Lemma nat_splits_succ (g : nat -> nat -> A) n :
  wsum (nat_splits (S n)) g == wsum (nat_splits n) (fun b c => g (S b) c + g b (S c)).
Proof.
  rewrite !nat_wsum.
  set (P := fun k => ntimes (binomial (S n) k) (g k (S n - k)%nat)).
  set (L := fun k => ntimes (binomial n k) (g (S k) (n - k)%nat)).
  set (Rt := fun k => ntimes (binomial n k) (g k (S (n - k)))).
  set (M := fun k => ntimes (binomial n (S k)) (g (S k) (n - k)%nat)).
  transitivity (sum L (S n) + sum Rt (S n)).
  2: { rewrite sum_plus; apply sum_ext; intros k _; unfold L, Rt; rewrite ntimes_plus; ring. }
  rewrite (sum_S_fun P), (sum_S_fun Rt).
  transitivity (P 0%nat + (sum L (S n) + sum M (S n))).
  { apply add_proper; [reflexivity|]; rewrite sum_plus; apply sum_ext; intros k Hk.
    unfold P, L, M; rewrite <- ntimes_add; reflexivity. }
  assert (HM : M n == 0) by (unfold M; rewrite binomial_gt by lia; reflexivity).
  rewrite (sum_S M n), HM, add0.
  rewrite (sum_ext M (fun k => Rt (S k)) n).
  2: { intros k Hk; unfold M, Rt.
       replace (n - k)%nat with (S (n - S k)) by lia; reflexivity. }
  unfold P, Rt; rewrite !Nat.sub_0_r.
  replace (binomial n 0) with 1%nat by (destruct n; reflexivity).
  change (binomial (S n) 0) with 1%nat; cbn [ntimes].
  ring.
Qed.
End NatIndex.

Lemma in_nat_splits n b c k :
  In (b, c, k) (nat_splits n) -> (b <= n /\ c = n - b /\ k = binomial n b)%nat.
Proof.
  unfold nat_splits; intros Hin; apply in_map_iff in Hin as [x [Hx Hin]].
  apply in_seq in Hin; injection Hx; intros; subst; lia.
Qed.

(** * Decompositions in products *)
Fixpoint prod_splits {J1 J2} (s1 : list (J1 * J1 * nat)) (s2 : list (J2 * J2 * nat))
  : list ((J1 * J2) * (J1 * J2) * nat) :=
  match s1 with
  | [] => []
  | (b1, c1, k1) :: s1' =>
      map (fun '(b2, c2, k2) => ((b1, b2), (c1, c2), (k1 * k2)%nat)) s2 ++ prod_splits s1' s2
  end.

Lemma in_prod_splits {J1 J2} (s1 : list (J1 * J1 * nat)) (s2 : list (J2 * J2 * nat)) b c k :
  In (b, c, k) (prod_splits s1 s2) ->
  exists k1 k2, In (fst b, fst c, k1) s1 /\ In (snd b, snd c, k2) s2.
Proof.
  induction s1 as [|[[b1 c1] k1] s1 IH]; simpl; [tauto|].
  intros Hin; apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [[[b2 c2] k2] [Heq Hin]]; injection Heq; intros; subst.
    exists k1, k2; simpl; auto.
  - destruct (IH Hin) as [k1' [k2 [H1 H2]]]; exists k1', k2; auto.
Qed.

Lemma wsum_prod_splits `{SemiRing} {J1 J2} (s1 : list (J1 * J1 * nat))
  (s2 : list (J2 * J2 * nat)) g :
  wsum (prod_splits s1 s2) g == wsum s1 (fun b1 c1 => wsum s2 (fun b2 c2 => g (b1, b2) (c1, c2))).
Proof.
  induction s1 as [|[[b1 c1] k1] s1 IH]; simpl; [reflexivity|].
  rewrite wsum_app, IH, wsum_ntimes; apply add_proper; [clear IH|reflexivity].
  induction s2 as [|[[b2 c2] k2] s2 IH2]; simpl; [reflexivity|].
  rewrite IH2, ntimes_mul, ntimes_comm; reflexivity.
Qed.

Lemma in_prod_splits_coeff {J1 J2} (s1 : list (J1 * J1 * nat)) (s2 : list (J2 * J2 * nat)) b c k :
  In (b, c, k) (prod_splits s1 s2) ->
  exists k1 k2, k = (k1 * k2)%nat /\ In (fst b, fst c, k1) s1 /\ In (snd b, snd c, k2) s2.
Proof.
  induction s1 as [|[[b1 c1] k1] s1 IH]; simpl; [tauto|].
  intros Hin; apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [[[b2 c2] k2] [Heq Hin]]; injection Heq; intros; subst.
    exists k1, k2; simpl; auto.
  - destruct (IH Hin) as [k1' [k2 [Hk [H1 H2]]]]; exists k1', k2; auto.
Qed.

Lemma in_prod_splits_intro {J1 J2} (s1 : list (J1 * J1 * nat)) (s2 : list (J2 * J2 * nat)) b1 c1 k1 b2 c2 k2 :
  In (b1, c1, k1) s1 -> In (b2, c2, k2) s2 -> In ((b1, b2), (c1, c2), (k1 * k2)%nat) (prod_splits s1 s2).
Proof.
  intros H1 H2; induction s1 as [|[[b c] k] s1 IH]; [destruct H1|]; simpl; apply in_or_app.
  destruct H1 as [E|H1]; [left|right; auto].
  injection E; intros; subst. exact (in_map (fun '(b2, c2, k2) => ((b1, b2), (c1, c2), (k1 * k2)%nat)) _ _ H2).
Qed.

Lemma NoDup_flat_map_disjoint {A B} (f : A -> list B) (l : list A) :
  NoDup l -> (forall i, In i l -> NoDup (f i)) ->
  (forall i j b, In i l -> In j l -> In b (f i) -> In b (f j) -> i = j) ->
  NoDup (flat_map f l).
Proof.
  induction l as [|i l IH]; simpl; intros Hl Hf Hd; [constructor|].
  inversion Hl as [|? ? Hi Hl']; subst.
  apply NoDup_app; [apply Hf; auto | apply IH; auto; intros; eapply Hd; eauto |].
  intros b Hb Hb'; apply in_flat_map in Hb' as [j [Hj Hbj]].
  apply Hi; rewrite (Hd i j b); auto.
Qed.

Lemma NoDup_list_prod {A B} (l : list A) (l' : list B) :
  NoDup l -> NoDup l' -> NoDup (list_prod l l').
Proof.
  intros Hl Hl'; rewrite list_prod_as_flat_map.
  apply NoDup_flat_map_disjoint; auto.
  - intros i _; clear Hl; induction Hl' as [|y l' Hy _ IH]; simpl; constructor; auto.
    intros Hin; apply in_map_iff in Hin as [z [Ez Hz]]; injection Ez; intros; subst; auto.
  - intros i j b _ _ Hi Hj; apply in_map_iff in Hi as [x [<- _]].
    apply in_map_iff in Hj as [y [Hy _]]; congruence.
Qed.

Lemma prod_splits_nodup {J1 J2} (s1 : list (J1 * J1 * nat)) (s2 : list (J2 * J2 * nat)) :
  NoDup (map fst s1) -> NoDup (map fst s2) -> NoDup (map fst (prod_splits s1 s2)).
Proof.
  intros H1 H2; induction s1 as [|[[b1 c1] k1] s1 IH]; simpl; [constructor|].
  inversion H1 as [|? ? Hn H1']; subst; rewrite map_app; apply NoDup_app.
  - rewrite map_map; clear IH H1 H1' Hn; induction s2 as [|[[b2 c2] k2] s2 IH2]; simpl;
      [constructor|].
    inversion H2 as [|? ? Hn H2']; subst; constructor; auto.
    intros Hin; apply Hn; apply in_map_iff in Hin as [[[b c] k] [Heq Hin]].
    injection Heq; intros; subst; apply in_map_iff; exists (b2, c2, k); auto.
  - apply IH, H1'.
  - intros [b c] Hb Hb'; rewrite map_map in Hb.
    apply in_map_iff in Hb as [[[b2 c2] k2] [Heq _]]; injection Heq; intros; subst.
    apply in_map_iff in Hb' as [[[b c] k] [Heq' Hin]]; simpl in Heq'; subst.
    apply in_prod_splits in Hin as [k1' [_ [Hin _]]]; apply Hn.
    apply in_map_iff; exists (b1, c1, k1').
    injection Heq'; intros; subst; simpl in Hin; split; [reflexivity|exact Hin].
Qed.

(** * Multi-indices *)
Fixpoint multi_index (d : nat) : Type :=
  match d with
  | O => unit
  | S d' => (nat * multi_index d')%type
  end.

Fixpoint mi0 d : multi_index d :=
  match d return multi_index d with O => tt | S d' => (0%nat, mi0 d') end.

Fixpoint mi_add d : multi_index d -> multi_index d -> multi_index d :=
  match d return multi_index d -> multi_index d -> multi_index d with
  | O => fun _ _ => tt
  | S d' => fun a b => (fst a + fst b, mi_add d' (snd a) (snd b))%nat
  end.

Definition mi_eq_dec d : forall a b : multi_index d, {a = b} + {a <> b}.
Proof.
  induction d as [|d IH]; intros a b; [left; destruct a, b; reflexivity|].
  destruct a as [a1 a2], b as [b1 b2].
  destruct (Nat.eq_dec a1 b1), (IH a2 b2); [left; congruence|right; congruence..].
Defined.

Fixpoint mi_splits d : multi_index d -> list (multi_index d * multi_index d * nat) :=
  match d return multi_index d -> list (multi_index d * multi_index d * nat) with
  | O => fun _ => [(tt, tt, 1%nat)]
  | S d' => fun a => prod_splits (nat_splits (fst a)) (mi_splits d' (snd a))
  end.

Fixpoint mi_degree d : multi_index d -> nat :=
  match d return multi_index d -> nat with
  | O => fun _ => 0%nat
  | S d' => fun a => (fst a + mi_degree d' (snd a))%nat
  end.

Fixpoint mi_fact d : multi_index d -> nat :=
  match d return multi_index d -> nat with
  | O => fun _ => 1%nat
  | S d' => fun a => (fact (fst a) * mi_fact d' (snd a))%nat
  end.

Fixpoint mi_of_degree d (n : nat) : list (multi_index d) :=
  match d return list (multi_index d) with
  | O => match n with O => [tt] | S _ => [] end
  | S d' => flat_map (fun k => map (pair k) (mi_of_degree d' (n - k))) (seq 0 (S n))
  end.

Fixpoint mi_unit d (i : nat) : multi_index d :=
  match d return multi_index d with
  | O => tt
  | S d' => match i with O => (1%nat, mi0 d') | S i' => (0%nat, mi_unit d' i') end
  end.

Fixpoint mi_coord d (i : nat) : multi_index d -> nat :=
  match d return multi_index d -> nat with
  | O => fun _ => 0%nat
  | S d' => fun a => match i with O => fst a | S i' => mi_coord d' i' (snd a) end
  end.

Section Laws.
Context {S : Type} `{SemiRing (A := S)}.
Add Ring SRing : (ComSemiRingTheory (A := S)).

Lemma mi_wsum_S d a (g : multi_index (Datatypes.S d) -> multi_index (Datatypes.S d) -> S) :
  wsum (mi_splits (Datatypes.S d) a) g
  == wsum (nat_splits (fst a)) (fun b1 c1 => wsum (mi_splits d (snd a)) (fun b2 c2 => g (b1, b2) (c1, c2))).
Proof. apply wsum_prod_splits. Qed.

Lemma mi_splits_unit d (f : multi_index d -> S) a :
  wsum (mi_splits d a) (fun b c => if mi_eq_dec d b (mi0 d) then f c else 0) == f a.
Proof.
  revert f a; induction d as [|d IH]; intros f a.
  - destruct a; simpl; rewrite !add0; reflexivity.
  - destruct a as [a1 a2]; rewrite mi_wsum_S; cbn [fst snd].
    transitivity (wsum (nat_splits a1) (fun b1 c1 => if Nat.eq_dec b1 0 then f (c1, a2) else 0));
      [|apply (nat_splits_unit (fun c1 => f (c1, a2)))].
    apply wsum_ext; intros b1 c1.
    transitivity (wsum (mi_splits d a2) (fun b2 c2 =>
      if mi_eq_dec d b2 (mi0 d) then (if Nat.eq_dec b1 0 then f (c1, c2) else 0) else 0)).
    + apply wsum_ext; intros b2 c2.
      destruct (mi_eq_dec (Datatypes.S d) (b1, b2) (mi0 (Datatypes.S d))) as [E|E],
        (Nat.eq_dec b1 0), (mi_eq_dec d b2 (mi0 d)); cbn in E; try reflexivity; congruence.
    + rewrite (IH (fun c2 => if Nat.eq_dec b1 0 then f (c1, c2) else 0)); reflexivity.
Qed.

Lemma mi_splits_comm d (f : multi_index d -> multi_index d -> S) a :
  wsum (mi_splits d a) f == wsum (mi_splits d a) (fun b c => f c b).
Proof.
  revert f a; induction d as [|d IH]; intros f a; [destruct a; reflexivity|].
  destruct a as [a1 a2]; rewrite !mi_wsum_S; cbn [fst snd].
  etransitivity; [apply nat_splits_comm|]; apply wsum_ext; intros b1 c1; apply IH.
Qed.

Lemma mi_splits_assoc d (f : multi_index d -> multi_index d -> multi_index d -> S) a :
  wsum (mi_splits d a) (fun e g => wsum (mi_splits d e) (fun b c => f b c g))
  == wsum (mi_splits d a) (fun b h => wsum (mi_splits d h) (fun c g => f b c g)).
Proof.
  revert f a; induction d as [|d IH]; intros f a; [destruct a; reflexivity|].
  destruct a as [a1 a2]; rewrite !mi_wsum_S; cbn [fst snd].
  transitivity (wsum (nat_splits a1) (fun d1 e1 => wsum (nat_splits d1) (fun b1 c1 =>
                 wsum (mi_splits d a2) (fun d2 e2 => wsum (mi_splits d d2) (fun b2 c2 =>
                   f (b1, b2) (c1, c2) (e1, e2)))))).
  { apply wsum_ext; intros d1 e1; rewrite <- wsum_swap.
    apply wsum_ext; intros d2 e2; rewrite mi_wsum_S; reflexivity. }
  transitivity (wsum (nat_splits a1) (fun b1 h1 => wsum (nat_splits h1) (fun c1 e1 =>
                 wsum (mi_splits d a2) (fun b2 h2 => wsum (mi_splits d h2) (fun c2 e2 =>
                   f (b1, b2) (c1, c2) (e1, e2)))))).
  { etransitivity; [|apply nat_splits_assoc]; apply wsum_ext; intros d1 e1.
    apply wsum_ext; intros b1 c1; apply IH. }
  apply wsum_ext; intros b1 h1; rewrite wsum_swap.
  apply wsum_ext; intros b2 h2; rewrite mi_wsum_S; reflexivity.
Qed.
End Laws.

Lemma mi_splits_add d a b c k : In (b, c, k) (mi_splits d a) -> mi_add d b c = a.
Proof.
  revert a b c k; induction d as [|d IH]; intros a b c k Hin; [destruct a, b, c; reflexivity|].
  destruct a as [a1 a2].
  destruct (in_prod_splits (nat_splits a1) (mi_splits d a2) b c k Hin) as [k1 [k2 [H1 H2]]].
  apply in_nat_splits in H1 as [Hb [Hc _]]. apply IH in H2.
  destruct b as [b1 b2], c as [c1 c2]; simpl in *; f_equal; [lia|exact H2].
Qed.

Lemma mi_splits_complete d b c : exists k, In (b, c, k) (mi_splits d (mi_add d b c)).
Proof.
  induction d as [|d IH]; [destruct b, c; exists 1%nat; left; reflexivity|].
  destruct b as [b1 b2], c as [c1 c2], (IH b2 c2) as [k Hk].
  exists (binomial (b1 + c1) b1 * k)%nat. apply in_prod_splits_intro; [|exact Hk].
  apply in_map_iff. exists b1. split; [simpl; repeat f_equal; lia|apply in_seq; simpl; lia].
Qed.

Lemma mi_fact_pos d a : (0 < mi_fact d a)%nat.
Proof.
  induction d as [|d IH]; simpl; [lia|]. apply Nat.mul_pos_pos; [apply lt_O_fact|apply IH].
Qed.

Lemma mi_splits_degree d a b c k : In (b, c, k) (mi_splits d a) ->
  (mi_degree d b + mi_degree d c = mi_degree d a)%nat.
Proof.
  intros Hin. rewrite <- (mi_splits_add d a b c k Hin). clear.
  induction d as [|d IH]; simpl; [reflexivity|]. rewrite <- IH. lia.
Qed.

Lemma mi_splits_fact d a b c k : In (b, c, k) (mi_splits d a) ->
  (k * mi_fact d b * mi_fact d c = mi_fact d a)%nat.
Proof.
  revert a b c k; induction d as [|d IH]; intros a b c k Hin.
  - destruct Hin as [E|[]]; injection E; intros; subst; reflexivity.
  - destruct a as [a1 a2].
    destruct (in_prod_splits_coeff (nat_splits a1) (mi_splits d a2) b c k Hin) as [k1 [k2 [-> [H1 H2]]]].
    apply in_nat_splits in H1 as [Hb [Hc Hk]]. apply IH in H2.
    destruct b as [b1 b2], c as [c1 c2]; cbn [fst snd mi_fact] in *; subst c1 k1.
    rewrite <- H2, <- (binomial_fact a1 b1) by exact Hb. ring.
Qed.

Lemma mi_of_degree_spec d n a : In a (mi_of_degree d n) <-> mi_degree d a = n.
Proof.
  revert n; induction d as [|d IH]; intros n.
  - destruct a, n; simpl; split; auto; try tauto; discriminate.
  - destruct a as [a1 a2].
    change (In (a1, a2) (flat_map (fun k => map (pair k) (mi_of_degree d (n - k))) (seq 0 (Datatypes.S n)))
            <-> (a1 + mi_degree d a2)%nat = n).
    rewrite in_flat_map; split.
    + intros [k [Hk Ha]]; apply in_seq in Hk; apply in_map_iff in Ha as [x [E Hx]].
      injection E; intros; subst; apply IH in Hx; lia.
    + intros Hn; exists a1; split; [apply in_seq; lia|].
      apply in_map; apply IH; lia.
Qed.

Lemma mi_of_degree_nodup d n : NoDup (mi_of_degree d n).
Proof.
  revert n; induction d as [|d IH]; intros n.
  - destruct n; repeat constructor; auto.
  - change (NoDup (flat_map (fun k => map (pair k) (mi_of_degree d (n - k))) (seq 0 (Datatypes.S n)))).
    apply NoDup_flat_map_disjoint; [apply seq_NoDup| |].
    + intros k _; apply NoDup_map_NoDup_ForallPairs; [intros x y _ _ E; injection E; auto|apply IH].
    + intros i j b _ _ Hi Hj; apply in_map_iff in Hi as [x [<- _]].
      apply in_map_iff in Hj as [y [E _]]; injection E; auto.
Qed.

Lemma mi_splits_nodup d a : NoDup (map fst (mi_splits d a)).
Proof.
  induction d as [|d IH]; [destruct a; repeat constructor; auto|].
  destruct a as [a1 a2].
  apply (prod_splits_nodup (nat_splits a1) (mi_splits d a2)); [|apply IH].
  unfold nat_splits; rewrite map_map.
  apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
  intros x y _ _ Hxy; injection Hxy; auto.
Qed.

Lemma mi_add0 d (a : multi_index d) : mi_add d a (mi0 d) = a.
Proof.
  induction d as [|d IH]; [destruct a; reflexivity|].
  destruct a as [n b]; simpl in *; rewrite IH; f_equal; lia.
Qed.

Lemma mi_degree0 d : mi_degree d (mi0 d) = 0%nat.
Proof. induction d as [|d IH]; [reflexivity|simpl; rewrite IH; reflexivity]. Qed.

Lemma mi_fact0 d : mi_fact d (mi0 d) = 1%nat.
Proof. induction d as [|d IH]; [reflexivity|simpl; rewrite IH; reflexivity]. Qed.

Lemma mi_degree0_eq d (a : multi_index d) : mi_degree d a = 0%nat -> a = mi0 d.
Proof.
  induction d as [|d IH]; [destruct a; reflexivity|].
  destruct a as [n b]; simpl; intros H; rewrite (IH b) by lia; f_equal; lia.
Qed.

Lemma mi_add_unit d i (a : multi_index (S d)) :
  mi_add (S d) a (mi_unit (S d) i) =
  match i with O => (S (fst a), snd a) | S i' => (fst a, mi_add d (snd a) (mi_unit d i')) end.
Proof.
  destruct a as [n b], i as [|i]; simpl.
  - rewrite mi_add0; f_equal; lia.
  - f_equal; lia.
Qed.

Lemma mi_pred d (a : multi_index d) : mi_degree d a <> 0%nat ->
  exists i b, (i < d)%nat /\ a = mi_add d b (mi_unit d i).
Proof.
  induction d as [|d IH]; [destruct a; simpl; lia|].
  destruct a as [[|n] b]; intros H.
  - destruct (IH b) as [i [c [Hi E]]]; [simpl in H; exact H|].
    exists (S i), (0%nat, c); split; [lia|]. subst b; symmetry; exact (mi_add_unit d (S i) (0%nat, c)).
  - exists 0%nat, (n, b); split; [lia|]. symmetry; exact (mi_add_unit d 0 (n, b)).
Qed.

Lemma mi_add_comm d (a b : multi_index d) : mi_add d a b = mi_add d b a.
Proof.
  induction d as [|d IH]; [destruct a, b; reflexivity|].
  destruct a, b; simpl; f_equal; [lia|apply IH].
Qed.

Lemma mi_add_assoc d (a b c : multi_index d) : mi_add d (mi_add d a b) c = mi_add d a (mi_add d b c).
Proof.
  induction d as [|d IH]; [destruct a, b, c; reflexivity|].
  destruct a, b, c; simpl; f_equal; [lia|apply IH].
Qed.

Lemma mi_add_unit_comm d i j (a : multi_index d) :
  mi_add d (mi_add d a (mi_unit d i)) (mi_unit d j) = mi_add d (mi_add d a (mi_unit d j)) (mi_unit d i).
Proof. rewrite !mi_add_assoc, (mi_add_comm d (mi_unit d i)); reflexivity. Qed.

Lemma mi_add_unit_inj d i a b : (i < d)%nat ->
  mi_add d a (mi_unit d i) = mi_add d b (mi_unit d i) -> a = b.
Proof.
  revert i a b; induction d as [|d IH]; intros i a b Hi; [lia|].
  rewrite !mi_add_unit; destruct a as [n a], b as [m b], i as [|i]; simpl.
  - intros E; injection E; intros; subst; reflexivity.
  - intros E; injection E; intros E2 ->; f_equal; apply (IH i); [lia|exact E2].
Qed.

Lemma mi_degree_add_unit d i a : (i < d)%nat -> mi_degree d (mi_add d a (mi_unit d i)) = S (mi_degree d a).
Proof.
  revert i a; induction d as [|d IH]; intros i a Hi; [lia|].
  rewrite mi_add_unit; destruct a as [n a], i as [|i]; simpl; [reflexivity|rewrite (IH i a) by lia; lia].
Qed.

Lemma mi_coord_add_unit d i a : (i < d)%nat -> mi_coord d i (mi_add d a (mi_unit d i)) = S (mi_coord d i a).
Proof.
  revert i a; induction d as [|d IH]; intros i a Hi; [lia|].
  rewrite mi_add_unit; destruct a as [n a], i as [|i]; simpl; [reflexivity|apply IH; lia].
Qed.

Lemma mi_coord0 d j : mi_coord d j (mi0 d) = 0%nat.
Proof. revert j; induction d as [|d IH]; intros [|j]; simpl; auto. Qed.

Lemma mi_coord_unit_same d i : (i < d)%nat -> mi_coord d i (mi_unit d i) = 1%nat.
Proof.
  revert i; induction d as [|d IH]; intros [|i] Hi; simpl; [lia|lia|reflexivity|apply IH; lia].
Qed.

Lemma mi_coord_unit_other d i j : j <> i -> mi_coord d j (mi_unit d i) = 0%nat.
Proof.
  revert i j; induction d as [|d IH]; intros i j N; [reflexivity|].
  destruct i as [|i], j as [|j]; simpl; [lia|apply mi_coord0|reflexivity|apply IH; lia].
Qed.

Lemma mi_fact_add_unit d i a : (i < d)%nat ->
  mi_fact d (mi_add d a (mi_unit d i)) = (mi_fact d a * S (mi_coord d i a))%nat.
Proof.
  revert i a; induction d as [|d IH]; intros i a Hi; [lia|].
  rewrite mi_add_unit; destruct a as [n a], i as [|i]; simpl.
  - lia.
  - rewrite (IH i a) by lia; lia.
Qed.

Lemma mi_coord_sum d a : fold_right plus 0%nat (map (fun i => mi_coord d i a) (seq 0 d)) = mi_degree d a.
Proof.
  induction d as [|d IH]; [reflexivity|]. destruct a as [n a].
  cbn [seq map fold_right mi_coord fst snd]; rewrite <- seq_shift, map_map; cbn [mi_coord snd].
  rewrite IH; reflexivity.
Qed.

Lemma mi_splits_add_unit {S} {SS : Setoid S} {SR : @RawRing S SS} {SSR : @SemiRing S SS SR}
  d (g : multi_index d -> multi_index d -> S) i a : (i < d)%nat ->
  wsum (mi_splits d (mi_add d a (mi_unit d i))) g
  == wsum (mi_splits d a) (fun b c => g (mi_add d b (mi_unit d i)) c + g b (mi_add d c (mi_unit d i))).
Proof.
  revert g i a; induction d as [|d IH]; intros g i a Hi; [lia|].
  rewrite mi_add_unit; destruct a as [n b]; destruct i as [|i]; rewrite !mi_wsum_S; cbn [fst snd].
  - rewrite nat_splits_succ.
    apply wsum_ext; intros b1 c1; rewrite <- wsum_plus; apply wsum_ext; intros b2 c2.
    rewrite !mi_add_unit; reflexivity.
  - apply wsum_ext; intros b1 c1; rewrite (IH _ i b ltac:(lia)).
    apply wsum_ext; intros b2 c2; rewrite !mi_add_unit; reflexivity.
Qed.

Lemma mi_wsum0 {S} {SS : Setoid S} {SR : @RawRing S SS} {SSR : @SemiRing S SS SR}
  d (g : multi_index d -> multi_index d -> S) : wsum (mi_splits d (mi0 d)) g == g (mi0 d) (mi0 d).
Proof.
  induction d as [|d IH]; [unfold wsum; simpl; rewrite !add0; reflexivity|].
  rewrite mi_wsum_S; cbn [mi0 fst snd]; unfold wsum at 1; simpl.
  rewrite (IH (fun b2 c2 => g (0%nat, b2) (0%nat, c2))), !add0; reflexivity.
Qed.

(** * Index sets *)
Open Scope algebra_scope.

Class IndexSet (J : Type) := {
  idx_dim : nat;
  to_mi : J -> multi_index idx_dim;
  of_mi : multi_index idx_dim -> J;
  to_of_mi : forall a, to_mi (of_mi a) = a;
  of_to_mi : forall a, of_mi (to_mi a) = a
}.

Section Operations.
Context {J : Type} `{IndexSet J}.

Definition idx_eq_dec (a b : J) : {a = b} + {a <> b}.
Proof.
  destruct (mi_eq_dec idx_dim (to_mi a) (to_mi b)) as [E|E]; [left|right].
  - rewrite <- (of_to_mi a), <- (of_to_mi b), E; reflexivity.
  - intros ->; apply E; reflexivity.
Defined.

Definition idx0 : J := of_mi (mi0 idx_dim).
Definition idx_add (a b : J) : J := of_mi (mi_add idx_dim (to_mi a) (to_mi b)).
Definition splits (a : J) : list (J * J * nat) :=
  map (fun t => (of_mi (fst (fst t)), of_mi (snd (fst t)), snd t)) (mi_splits idx_dim (to_mi a)).
Definition degree (a : J) : nat := mi_degree idx_dim (to_mi a).
Definition idx_fact (a : J) : nat := mi_fact idx_dim (to_mi a).
Definition of_degree (n : nat) : list J := map of_mi (mi_of_degree idx_dim n).
Definition idx_unit (i : nat) : J := of_mi (mi_unit idx_dim i).
Definition idx_coord (i : nat) (a : J) : nat := mi_coord idx_dim i (to_mi a).

Lemma to_mi_inj a b : to_mi a = to_mi b -> a = b.
Proof. intros E; rewrite <- (of_to_mi a), <- (of_to_mi b), E; reflexivity. Qed.

Lemma to_mi_add a b : to_mi (idx_add a b) = mi_add idx_dim (to_mi a) (to_mi b).
Proof. apply to_of_mi. Qed.

Lemma to_mi_unit i : to_mi (idx_unit i) = mi_unit idx_dim i.
Proof. apply to_of_mi. Qed.

Lemma in_splits a b c k : In (b, c, k) (splits a) -> In (to_mi b, to_mi c, k) (mi_splits idx_dim (to_mi a)).
Proof.
  unfold splits; intros Hin; apply in_map_iff in Hin as [[[b' c'] k'] [E Hin]].
  injection E; intros; subst; rewrite !to_of_mi; exact Hin.
Qed.

Lemma splits_add a b c k : In (b, c, k) (splits a) -> idx_add b c = a.
Proof.
  intros Hin; apply in_splits, mi_splits_add in Hin.
  unfold idx_add; rewrite Hin; apply of_to_mi.
Qed.

Lemma splits_complete (b c : J) : exists k, In (b, c, k) (splits (idx_add b c)).
Proof.
  destruct (mi_splits_complete idx_dim (to_mi b) (to_mi c)) as [k Hk]. exists k.
  apply in_map_iff. exists (to_mi b, to_mi c, k). simpl. rewrite !of_to_mi, to_mi_add. auto.
Qed.

Lemma idx_fact_pos a : (0 < idx_fact a)%nat.
Proof. apply mi_fact_pos. Qed.

Lemma splits_degree a b c k : In (b, c, k) (splits a) -> (degree b + degree c = degree a)%nat.
Proof. intros Hin; apply in_splits, mi_splits_degree in Hin; exact Hin. Qed.

Lemma splits_fact a b c k : In (b, c, k) (splits a) -> (k * idx_fact b * idx_fact c = idx_fact a)%nat.
Proof. intros Hin; apply in_splits, mi_splits_fact in Hin; exact Hin. Qed.

Lemma splits_nodup a : NoDup (map fst (splits a)).
Proof.
  assert (Hm : map fst (splits a) = map (fun p => (of_mi (fst p), of_mi (snd p)))
                                    (map fst (mi_splits idx_dim (to_mi a))))
    by (unfold splits; rewrite !map_map; reflexivity).
  rewrite Hm; apply NoDup_map_NoDup_ForallPairs; [|apply mi_splits_nodup].
  intros [x1 x2] [y1 y2] _ _ E; injection E; intros E2 E1.
  rewrite <- (to_of_mi x1), <- (to_of_mi x2), <- (to_of_mi y1), <- (to_of_mi y2), E1, E2; reflexivity.
Qed.

Lemma of_degree_spec n a : In a (of_degree n) <-> degree a = n.
Proof.
  unfold of_degree, degree; rewrite in_map_iff; split.
  - intros [x [<- Hx]]; rewrite to_of_mi; apply mi_of_degree_spec, Hx.
  - intros Hn; exists (to_mi a); split; [apply of_to_mi|apply mi_of_degree_spec, Hn].
Qed.

Lemma of_degree_nodup n : NoDup (of_degree n).
Proof.
  apply NoDup_map_NoDup_ForallPairs; [|apply mi_of_degree_nodup].
  intros x y _ _ E; rewrite <- (to_of_mi x), <- (to_of_mi y), E; reflexivity.
Qed.

Lemma degree_idx0 : degree idx0 = 0%nat.
Proof. unfold degree, idx0; rewrite to_of_mi; apply mi_degree0. Qed.

Lemma fact_idx0 : idx_fact idx0 = 1%nat.
Proof. unfold idx_fact, idx0; rewrite to_of_mi; apply mi_fact0. Qed.

Lemma add_unit_inj i a b : (i < idx_dim)%nat -> idx_add a (idx_unit i) = idx_add b (idx_unit i) -> a = b.
Proof.
  intros Hi E; apply (f_equal to_mi) in E; rewrite !to_mi_add, !to_mi_unit in E.
  apply to_mi_inj, (mi_add_unit_inj idx_dim i _ _ Hi E).
Qed.

Lemma degree_add_unit i a : (i < idx_dim)%nat -> degree (idx_add a (idx_unit i)) = S (degree a).
Proof. intros Hi; unfold degree; rewrite to_mi_add, to_mi_unit; apply mi_degree_add_unit, Hi. Qed.

Lemma coord_add_unit i a : (i < idx_dim)%nat -> idx_coord i (idx_add a (idx_unit i)) = S (idx_coord i a).
Proof. intros Hi; unfold idx_coord; rewrite to_mi_add, to_mi_unit; apply mi_coord_add_unit, Hi. Qed.

Lemma fact_add_unit i a : (i < idx_dim)%nat ->
  idx_fact (idx_add a (idx_unit i)) = (idx_fact a * S (idx_coord i a))%nat.
Proof. intros Hi; unfold idx_fact, idx_coord; rewrite to_mi_add, to_mi_unit; apply mi_fact_add_unit, Hi. Qed.

Lemma coord_sum a : fold_right plus 0%nat (map (fun i => idx_coord i a) (seq 0 idx_dim)) = degree a.
Proof. apply mi_coord_sum. Qed.

Lemma add_unit_comm i j a :
  idx_add (idx_add a (idx_unit i)) (idx_unit j) = idx_add (idx_add a (idx_unit j)) (idx_unit i).
Proof. apply to_mi_inj; rewrite !to_mi_add, !to_mi_unit; apply mi_add_unit_comm. Qed.

Section Sums.
Context {S : Type} `{SemiRing (A := S)}.

Lemma wsum_splits a (g : J -> J -> S) :
  wsum (splits a) g == wsum (mi_splits idx_dim (to_mi a)) (fun b c => g (of_mi b) (of_mi c)).
Proof.
  unfold splits; induction (mi_splits idx_dim (to_mi a)) as [|[[b c] k] l IH]; simpl; [reflexivity|].
  rewrite IH; reflexivity.
Qed.

Lemma splits_unit (f : J -> S) a :
  wsum (splits a) (fun b c => if idx_eq_dec b idx0 then f c else 0) == f a.
Proof.
  rewrite wsum_splits; etransitivity; [|rewrite <- (of_to_mi a) at 1;
    apply (mi_splits_unit idx_dim (fun c => f (of_mi c)) (to_mi a))].
  apply wsum_ext; intros b c.
  destruct (idx_eq_dec (of_mi b) idx0) as [E|E], (mi_eq_dec idx_dim b (mi0 idx_dim)) as [E'|E'];
    try reflexivity; exfalso.
  - apply E'; rewrite <- (to_of_mi b), E; apply to_of_mi.
  - apply E; rewrite E'; reflexivity.
Qed.

Lemma splits_comm (f : J -> J -> S) a : wsum (splits a) f == wsum (splits a) (fun b c => f c b).
Proof. rewrite !wsum_splits; apply mi_splits_comm. Qed.

Lemma splits_assoc (f : J -> J -> J -> S) a :
  wsum (splits a) (fun d e => wsum (splits d) (fun b c => f b c e))
  == wsum (splits a) (fun b h => wsum (splits h) (fun c e => f b c e)).
Proof.
  rewrite !wsum_splits.
  transitivity (wsum (mi_splits idx_dim (to_mi a)) (fun d e =>
    wsum (mi_splits idx_dim d) (fun b c => f (of_mi b) (of_mi c) (of_mi e)))).
  { apply wsum_ext; intros d e; rewrite wsum_splits, to_of_mi; reflexivity. }
  rewrite mi_splits_assoc; apply wsum_ext; intros b h; rewrite wsum_splits, to_of_mi; reflexivity.
Qed.

Lemma splits_add_unit (g : J -> J -> S) i a : (i < idx_dim)%nat ->
  wsum (splits (idx_add a (idx_unit i))) g
  == wsum (splits a) (fun b c => g (idx_add b (idx_unit i)) c + g b (idx_add c (idx_unit i))).
Proof.
  intros Hi; rewrite !wsum_splits, to_mi_add, to_mi_unit, mi_splits_add_unit by exact Hi.
  apply wsum_ext; intros b c; unfold idx_add, idx_unit; rewrite !to_of_mi; reflexivity.
Qed.
End Sums.
End Operations.

#[global] Instance multi_index_IndexSet d : IndexSet (multi_index d) :=
  {| idx_dim := d; to_mi := fun a => a; of_mi := fun a => a;
     to_of_mi := fun a => eq_refl; of_to_mi := fun a => eq_refl |}.

#[global] Instance nat_IndexSet : IndexSet nat :=
  {| idx_dim := 1; to_mi := fun n => (n, tt); of_mi := fun a => fst a;
     to_of_mi := fun a => match a with (n, tt) => eq_refl end; of_to_mi := fun n => eq_refl |}.

Lemma nat_add_unit n : idx_add (J := nat) n (idx_unit 0) = S n.
Proof. cbn; lia. Qed.

Lemma nat_degree n : degree (J := nat) n = n.
Proof. cbn; lia. Qed.

Lemma nat_fact n : idx_fact (J := nat) n = fact n.
Proof. cbn; lia. Qed.

Lemma nat_splits_eq n : splits (J := nat) n = nat_splits n.
Proof.
  unfold splits; cbn [to_mi nat_IndexSet idx_dim mi_splits fst].
  generalize (nat_splits n) as l; induction l as [|[[b c] k] l IH]; [reflexivity|].
  cbn; rewrite Nat.mul_1_r; f_equal; exact IH.
Qed.

Lemma nat_of_degree n : of_degree (J := nat) n = [n].
Proof.
  unfold of_degree.
  change (map fst (flat_map (fun k => map (pair k) (mi_of_degree 0 (n - k))) (seq 0 (S n))) = [n]).
  assert (Z : forall l, (forall k, In k l -> k < n)%nat ->
            flat_map (fun k => map (pair k) (mi_of_degree 0 (n - k))) l = []).
  { induction l as [|k l IH]; intros Hl; [reflexivity|]; simpl.
    destruct (n - k)%nat eqn:E; [pose proof (Hl k (or_introl eq_refl)); lia|].
    apply IH; intros; apply Hl; right; assumption. }
  rewrite seq_S, flat_map_app, Z by (intros k Hk; apply in_seq in Hk; lia).
  simpl; rewrite Nat.sub_diag; reflexivity.
Qed.
