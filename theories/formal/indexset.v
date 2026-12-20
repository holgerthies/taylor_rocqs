(* Index sets for multivariate (Hurwitz) series: a type J with a bijection to the
   multi-indices N^d.  All operations (zero, addition, the decompositions a = b + c
   with their binomial coefficients, degree, factorial, the indices of each degree,
   unit vectors) are those of N^d (multiindex.v), carried over along the bijection.
   This fixes no representation of the indices; nat and N^1 are both instances. *)
From Stdlib Require Import Psatz Arith List Setoid Classes.SetoidClass.
Require Import algebra.
Require Export multiindex.
Import ListNotations.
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

(* Leibniz rule for the shift by e_i *)
Lemma splits_add_unit (g : J -> J -> S) i a : (i < idx_dim)%nat ->
  wsum (splits (idx_add a (idx_unit i))) g
  == wsum (splits a) (fun b c => g (idx_add b (idx_unit i)) c + g b (idx_add c (idx_unit i))).
Proof.
  intros Hi; rewrite !wsum_splits, to_mi_add, to_mi_unit, mi_splits_add_unit by exact Hi.
  apply wsum_ext; intros b c; unfold idx_add, idx_unit; rewrite !to_of_mi; reflexivity.
Qed.
End Sums.
End Operations.

(* N^d itself *)
#[global] Instance multi_index_IndexSet d : IndexSet (multi_index d) :=
  {| idx_dim := d; to_mi := fun a => a; of_mi := fun a => a;
     to_of_mi := fun a => eq_refl; of_to_mi := fun a => eq_refl |}.

(* nat as N^1 *)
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
