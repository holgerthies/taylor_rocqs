(*
   The Taylor coefficients of the solution at a point, one after another

   For y' = f(y), the coefficient of order n + 1 of y_i is the coefficient of order n of
   f_i(y), divided by n + 1. The coefficients of f_i(y) are computed by following the
   expression f_i, where products are Cauchy products.

   Definitions:
     state == an expression with the coefficients of the factors of its products so far
     next_coeff x n s == the coefficient of order n of the expression s, where x are the
         coefficients of order n of the variables
     taylor_table sc inj rhs N y == the coefficients of orders 0, ..., N at y, each as a
         list over the variables; sc n divides by n + 1
     column i l == the coefficients of the variable i

   Main results:
     taylor_table_rel : a relation preserved by the operations is preserved by
         taylor_table
     taylor_table_correct : taylor_table computes the Taylor coefficients P_(i,n)(y) / n!
*)
From Stdlib Require Import Psatz List ZArith QArith.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean combinatorics multiindex hurwitz hurwitzcomp formalsolution polynomial mpolynomial polydiff polyivp transfer.
Require Import normedspace.
Import ListNotations.

Section Algorithm.
Context {X : Type} `{X_rawRing : RawRing (A := X)}.

Inductive state :=
| SConst (c : X)
| SVar (i : nat)
| SAdd (a b : state)
| SScale (c : X) (a : state)
| SMul (a : state) (la : list X) (b : state) (lb : list X).

Fixpoint dot (la lb : list X) : X :=
  match la, lb with x :: la, y :: lb => x * y + dot la lb | _, _ => 0 end.

(* in SMul, the lists start with the highest order *)
Fixpoint next_coeff (x : list X) (n : nat) (s : state) : state * X :=
  match s with
  | SConst c => (s, match n with O => c | S _ => 0 end)
  | SVar i => (s, nth i x 0)
  | SAdd a b => let '(a, u) := next_coeff x n a in let '(b, v) := next_coeff x n b in (SAdd a b, u + v)
  | SScale c a => let '(a, u) := next_coeff x n a in (SScale c a, c * u)
  | SMul a la b lb => let '(a, u) := next_coeff x n a in let '(b, v) := next_coeff x n b in
      (SMul a (u :: la) b (v :: lb), dot (u :: la) (rev' (v :: lb)))
  end.

Fixpoint init_state {C : Type} `{RawRingWithOpp (A := C)} (inj : C -> X) (p : PolyExpr C) : state :=
  match p with
  | PConst c => SConst (inj c)
  | PVar i => SVar i
  | PAdd a b => SAdd (init_state inj a) (init_state inj b)
  | PSub a b => SAdd (init_state inj a) (SScale (inj (opp 1)) (init_state inj b))
  | POpp a => SScale (inj (opp 1)) (init_state inj a)
  | PMul (PConst c) b => SScale (inj c) (init_state inj b)
  | PMul a b => SMul (init_state inj a) [] (init_state inj b) []
  | PPow a n => (fix pow n := match n with
      | O => SConst 1
      | S O => init_state inj a
      | S n => SMul (init_state inj a) [] (pow n) [] end) n
  end.

Fixpoint coeffs_from (sc : nat -> X -> X) (m n : nat) (rows : list state) (x : list X) : list (list X) :=
  x :: match m with
  | O => []
  | S m => let r := map (next_coeff x n) rows in
           coeffs_from sc m (S n) (map fst r) (map (fun p => sc n (snd p)) r)
  end.

Definition taylor_table (sc : nat -> X -> X) {C : Type} `{RawRingWithOpp (A := C)} (inj : C -> X) {d}
  (rhs : (PolyExpr C)^d) : nat -> X^d -> list (list X) :=
  let rows := map (init_state inj) (proj1_sig rhs) in fun N y => coeffs_from sc N 0 rows (proj1_sig y).

Definition column (i : nat) (l : list (list X)) : list X := map (fun x => nth i x 0) l.
End Algorithm.
Arguments state : clear implicits.

(** * Relations *)
Section Relation.
Context {X Y : Type} `{SX : Setoid X} `{SY : Setoid Y} `{RX : @RawRing X SX} `{RY : @RawRing Y SY}.
Variable R : X -> Y -> Prop.
Hypothesis R0 : R 0 0.
Hypothesis R1 : R 1 1.
Hypothesis Radd : forall a b a' b', R a b -> R a' b' -> R (a + a') (b + b').
Hypothesis Rmul : forall a b a' b', R a b -> R a' b' -> R (a * a') (b * b').
Variables (sc : nat -> X -> X) (sc' : nat -> Y -> Y).
Hypothesis Rsc : forall n a b, R a b -> R (sc n a) (sc' n b).

Inductive state_rel : state X -> state Y -> Prop :=
| rel_const c c' : R c c' -> state_rel (SConst c) (SConst c')
| rel_var i : state_rel (SVar i) (SVar i)
| rel_add a a' b b' : state_rel a a' -> state_rel b b' -> state_rel (SAdd a b) (SAdd a' b')
| rel_scale c c' a a' : R c c' -> state_rel a a' -> state_rel (SScale c a) (SScale c' a')
| rel_mul a a' la la' b b' lb lb' : state_rel a a' -> Forall2 R la la' -> state_rel b b' -> Forall2 R lb lb' ->
    state_rel (SMul a la b lb) (SMul a' la' b' lb').

Lemma dot_rel la la' : Forall2 R la la' -> forall lb lb', Forall2 R lb lb' -> R (dot la lb) (dot la' lb').
Proof. induction 1; intros lb lb' [|]; cbn [dot]; auto. Qed.

Lemma Forall2_rev' la lb : Forall2 R la lb -> Forall2 R (rev' la) (rev' lb).
Proof.
  intros F. unfold rev'. rewrite <- !rev_alt. induction F; cbn [rev]; [constructor|]. apply Forall2_app; auto.
Qed.

Lemma next_coeff_rel x x' n s s' : Forall2 R x x' -> state_rel s s' ->
  state_rel (fst (next_coeff x n s)) (fst (next_coeff x' n s')) /\ R (snd (next_coeff x n s)) (snd (next_coeff x' n s')).
Proof.
  intros Hx. induction 1; cbn [next_coeff];
    repeat match goal with |- context [let '(_, _) := next_coeff ?x n ?a in _] => destruct (next_coeff x n a) eqn:? end; cbn [fst snd] in *.
  - split; [constructor; auto|destruct n; auto].
  - split; [constructor|apply nth_rel; auto].
  - split; [constructor; tauto|apply Radd; tauto].
  - split; [constructor; tauto|apply Rmul; tauto].
  - split; [constructor; try tauto; constructor; tauto|].
    apply dot_rel; [|apply Forall2_rev']; constructor; tauto.
Qed.

Lemma init_state_rel {C : Type} `{RawRingWithOpp (A := C)} (inj : C -> X) (inj' : C -> Y) :
  (forall c, R (inj c) (inj' c)) -> forall p, state_rel (init_state inj p) (init_state inj' p).
Proof.
  intros Ri. induction p; cbn [init_state]; try (repeat constructor; auto; fail).
  - destruct p1; constructor; auto.
  - induction n as [|[|n] IH]; [constructor; exact R1|exact IHp|]. constructor; auto.
Qed.

Lemma coeffs_from_rel m : forall n rows rows' x x', Forall2 state_rel rows rows' -> Forall2 R x x' ->
  Forall2 (Forall2 R) (coeffs_from sc m n rows x) (coeffs_from sc' m n rows' x').
Proof.
  induction m as [|m IH]; intros n rows rows' x x' Hr Hx; cbn [coeffs_from]; constructor; auto.
  apply IH; rewrite ?map_map; induction Hr; cbn [map]; constructor; auto;
    [|apply Rsc]; apply next_coeff_rel; auto.
Qed.

Lemma tuple_list_rel {d} (y : X^d) (z : Y^d) : trel R y z -> Forall2 R (proj1_sig y) (proj1_sig z).
Proof.
  destruct y as [l L]. destruct z as [l' L']. unfold trel, tuple_nth. cbn [proj1_sig]. intros H.
  revert l l' L L' H. induction d as [|d IH]; intros [|a l] [|b l'] L L' H; try discriminate; constructor.
  - exact (H 0%nat ltac:(lia) a b).
  - injection L as L. injection L' as L'. apply IH; [exact L|exact L'|]. intros i Hi u v. exact (H (S i) ltac:(lia) u v).
Qed.

Theorem taylor_table_rel {C : Type} `{RawRingWithOpp (A := C)} (inj : C -> X) (inj' : C -> Y) {d} (rhs : (PolyExpr C)^d) N y z i :
  (forall c, R (inj c) (inj' c)) -> trel R y z ->
  Forall2 R (column i (taylor_table sc inj rhs N y)) (column i (taylor_table sc' inj' rhs N z)).
Proof.
  intros Ri Hy.
  assert (T : Forall2 (Forall2 R) (taylor_table sc inj rhs N y) (taylor_table sc' inj' rhs N z)).
  { apply coeffs_from_rel; [|apply tuple_list_rel, Hy].
    induction (proj1_sig rhs); cbn [map]; constructor; auto. apply init_state_rel, Ri. }
  unfold column. induction T; cbn [map]; constructor; auto. apply nth_rel; auto.
Qed.
End Relation.

(** * Correctness *)
Section Correct.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Add Ring KRing : (ComRingTheory (A := CRcarrier CR)).
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Add Ring ERing : (ComSemiRingTheory (A := E)).

(* the coefficients F_n / n! of the series F *)
Definition coeff (F : H[nat, E]) n : E := (![n] *: F n)%V.

#[local] Instance coeff_proper : Proper (SetoidClass.equiv ==> eq ==> SetoidClass.equiv) coeff.
Proof. intros F G FG n ? <-. apply vscale_proper; [reflexivity|apply FG]. Qed.

Lemma coeff_add (F G : H[nat, E]) n : coeff (F + G) n == coeff F n + coeff G n.
Proof. unfold coeff. change ((F + G) n) with (F n + G n). rewrite !alg_add. apply vscale_addr. Qed.

Lemma binomial_invfact n k : (k <= n)%nat -> ntimes (binomial n k) (![n] : CRcarrier CR) == ![k] * ![n - k].
Proof.
  intros Hk. rewrite !invfact_Q, <- Qmult.
  rewrite <- (mul1 (inject_Q _)), ntimes_mult, ntimes_inject, <- Qmult. apply injectQ_proper.
  pose proof (binomial_fact n k Hk) as B. pose proof (lt_O_fact n). pose proof (lt_O_fact k). pose proof (lt_O_fact (n - k)).
  change (1 * Z.of_nat (binomial n k) * Z.pos (Pos.of_nat (fact k) * Pos.of_nat (fact (n - k))) = 1 * 1 * Z.pos (Pos.of_nat (fact n) * 1))%Z.
  rewrite Pos.mul_1_r, Pos2Z.inj_mul, <- !(positive_nat_Z (Pos.of_nat _)), !Nat2Pos.id by lia. rewrite <- B. nia.
Qed.

Lemma coeff_mul (F G : H[nat, E]) n : coeff (F * G) n == sum (fun k => coeff F k * coeff G (n - k)%nat) (S n).
Proof.
  unfold coeff. rewrite hurwitz_mul_nat.
  assert (S1 : forall (a : CRcarrier CR) (f : nat -> E) m, (a *: sum f m == sum (fun k => a *: f k) m)%V).
  { intros a f m. induction m as [|m IH]; [change (sum f 0) with (0 : E); change (sum (fun k => vscale a (f k)) 0) with (0 : E); rewrite alg_zero; apply vscale_vzero|].
    rewrite !sum_S, !alg_add, vscale_addr, IH. reflexivity. }
  rewrite S1. apply sum_ext. intros k Hk.
  rewrite ntimes_vscale, <- vscale_mul, mul_vscale_r, alg_scale_mul, <- vscale_mul.
  apply vscale_proper; [|reflexivity]. rewrite <- ntimes_mult, mul1, binomial_invfact by lia. ring.
Qed.

(** ** The coefficients so far *)
Definition history (f : nat -> E) n : list E := rev (map f (seq 0 n)).

Lemma history_S f n : history f (S n) = f n :: history f n.
Proof. unfold history. rewrite seq_S, map_app, rev_app_distr. reflexivity. Qed.

Lemma dot_history f g n : forall s, dot (history f n) (map g (seq s n)) == sum (fun j => f (n - S j)%nat * g (s + j)%nat) n.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|].
  rewrite history_S, sum_S_fun. cbn [seq map dot]. rewrite IH, Nat.sub_succ, Nat.sub_0_r, Nat.add_0_r.
  apply add_proper; [reflexivity|]. apply sum_ext. intros j Hj. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma dot_mul (F G : H[nat, E]) n la lb : Forall2 SetoidClass.equiv la (history (coeff F) (S n)) ->
  Forall2 SetoidClass.equiv lb (history (coeff G) (S n)) -> dot la (rev' lb) == coeff (F * G) n.
Proof.
  intros Ha Hb.
  assert (Ma : forall a b a' b' : E, a == b -> a' == b' -> a * a' == b * b') by (intros a b a' b' -> ->; reflexivity).
  assert (Aa : forall a b a' b' : E, a == b -> a' == b' -> a + a' == b + b') by (intros a b a' b' -> ->; reflexivity).
  rewrite (dot_rel SetoidClass.equiv (reflexivity 0) Aa Ma _ _ Ha _ _ (Forall2_rev' SetoidClass.equiv _ _ Hb)).
  unfold rev'. rewrite <- rev_alt. unfold history at 2. rewrite rev_involutive, dot_history.
  transitivity (coeff (G * F) n); [|apply coeff_proper; [apply hurwitz_mulC|reflexivity]].
  rewrite coeff_mul. apply sum_ext. intros k Hk. cbn [Nat.add Nat.sub]. apply mulC.
Qed.

(* s is the state of an expression with the value F, after the coefficients of orders
   below n; Y are the values of the variables *)
Variable Y : nat -> H[nat, E].
Inductive valid (n : nat) : state E -> H[nat, E] -> Prop :=
| valid_const c F : F 0%nat == c -> (forall k, F (S k) == 0) -> valid n (SConst c) F
| valid_var i F : F == Y i -> valid n (SVar i) F
| valid_add a b F G FG : valid n a F -> valid n b G -> FG == F + G -> valid n (SAdd a b) FG
| valid_scale c a F G : valid n a F -> (forall k, G k == c * F k) -> valid n (SScale c a) G
| valid_mul a la b lb F G FG : valid n a F -> valid n b G -> FG == F * G ->
    Forall2 SetoidClass.equiv la (history (coeff F) n) -> Forall2 SetoidClass.equiv lb (history (coeff G) n) ->
    valid n (SMul a la b lb) FG.

Lemma valid_proper n s F G : valid n s F -> F == G -> valid n s G.
Proof.
  assert (T : forall F G H : H[nat, E], F == G -> F == H -> G == H) by (intros F' G' H' E1 E2; rewrite <- E1; exact E2).
  destruct 1; intros Q; [constructor|constructor|econstructor|econstructor|econstructor]; eauto; intros; rewrite <- (Q _); auto.
Qed.

Lemma coeff_scale c (F G : H[nat, E]) n : (forall k, G k == c * F k) -> coeff G n == c * coeff F n.
Proof. intros HG. unfold coeff. rewrite HG. symmetry. apply mul_vscale_r. Qed.

Lemma next_coeff_valid x n s F : (forall i, nth i x 0 == coeff (Y i) n) -> valid n s F ->
  valid (S n) (fst (next_coeff x n s)) F /\ snd (next_coeff x n s) == coeff F n.
Proof.
  intros Hx. induction 1; cbn [next_coeff];
    repeat match goal with |- context [let '(_, _) := next_coeff ?x n ?a in _] => destruct (next_coeff x n a) eqn:? end; cbn [fst snd] in *.
  - split; [constructor; auto|]. unfold coeff. destruct n as [|n].
    + rewrite H0. symmetry. apply vscale1.
    + rewrite H1, alg_zero. symmetry. apply vscale_vzero.
  - split; [constructor; auto|]. rewrite Hx. apply coeff_proper; [symmetry; auto|reflexivity].
  - destruct IHvalid1 as [V1 E1], IHvalid2 as [V2 E2]. split; [econstructor; eauto|].
    rewrite E1, E2, <- coeff_add. apply coeff_proper; [symmetry; auto|reflexivity].
  - destruct IHvalid as [V1 E1]. split; [econstructor; eauto|]. rewrite E1. symmetry. apply coeff_scale; auto.
  - destruct IHvalid1 as [V1 E1], IHvalid2 as [V2 E2].
    assert (Ha : Forall2 SetoidClass.equiv (e :: la) (history (coeff F) (S n))) by (rewrite history_S; constructor; auto).
    assert (Hb : Forall2 SetoidClass.equiv (e0 :: lb) (history (coeff G) (S n))) by (rewrite history_S; constructor; auto).
    split; [econstructor; eauto|]. rewrite (dot_mul F G n _ _ Ha Hb). apply coeff_proper; [symmetry; auto|reflexivity].
Qed.

(** ** The initial states *)
Section Init.
Context {C : Type} `{RawRingWithOpp (A := C)} (inj : C -> E) {d : nat} (phi : @mpoly E d -> H[nat, E]) `{!SemiRingHom phi}.
Hypothesis phi_const : forall c, phi (const_to_mpoly d c) 0%nat == c /\ forall k, phi (const_to_mpoly d c) (S k) == 0.
Hypothesis phi_var : forall i, phi (poly_comp1 i) == Y i.

Lemma phi_scale c q k : phi (const_to_mpoly d c * q) k == c * phi q k.
Proof.
  destruct (phi_const c) as [P0 PS]. 
  transitivity ((phi (const_to_mpoly d c) * phi q) k); [exact (hom_mul (f := phi) (const_to_mpoly d c) q k)|].
  rewrite hurwitz_mul_nat, (sum_single _ 0); [|lia|].
  - rewrite Nat.sub_0_r, P0. replace (binomial k 0) with 1%nat by (destruct k; reflexivity). apply add0.
  - intros [|i] _ Hi; [lia|]. rewrite PS. transitivity (ntimes (binomial k (S i)) (0 : E)); [apply ntimes_proper; rewrite mulC; apply mul0|apply ntimes_zero].
Qed.

Lemma init_state_valid p : valid 0 (init_state inj p) (phi (make_poly inj d p)).
Proof.
  induction p; cbn [init_state make_poly PolyExpr_rect].
  - destruct (phi_const (inj c)). constructor; auto.
  - constructor. apply phi_var.
  - econstructor; [exact IHp1|exact IHp2|apply hom_add].
  - econstructor; [exact IHp1|econstructor; [exact IHp2|intros k; apply phi_scale]|apply hom_add].
  - econstructor; [exact IHp|]. intros k. apply phi_scale.
  - assert (G : valid 0 (SMul (init_state inj p1) [] (init_state inj p2) []) (phi (make_poly inj d p1 * make_poly inj d p2)))
      by (econstructor; [exact IHp1|exact IHp2|apply hom_mul|constructor|constructor]).
    destruct p1; try exact G. econstructor; [exact IHp2|]. intros k. apply phi_scale.
  - change (valid 0 ((fix pow n := match n with O => SConst 1 | S O => init_state inj p | S n => SMul (init_state inj p) [] (pow n) [] end) n)
      (phi (npow (make_poly inj d p) n))).
    destruct n as [|n].
    + pose proof (hom_one (f := phi)) as P1. constructor; [exact (P1 0%nat)|]. intros k. exact (P1 (S k)).
    + induction n as [|n IHn].
      * apply (valid_proper 0 _ (phi (make_poly inj d p))); [exact IHp|]. apply (hom_proper (f := phi)). symmetry. apply mul1.
      * econstructor; [exact IHp|exact IHn|apply hom_mul|constructor|constructor].
Qed.
End Init.

(** ** The table *)
Section Table.
Context {d : nat} (G : nat -> H[nat, E]) (sc : nat -> E -> E).
Hypothesis sc_spec : forall n x, sc n x == (inv_Sn n *: x)%V.
Hypothesis Y_ode : forall i n, (i < d)%nat -> Y i (S n) == G i n.
Hypothesis Y_other : forall i n, (d <= i)%nat -> Y i n == 0.

Lemma coeffs_from_correct m : forall n rows x, length rows = d -> length x = d ->
  (forall i, (i < d)%nat -> valid n (nth i rows (SConst 0)) (G i)) -> (forall i, nth i x 0 == coeff (Y i) n) ->
  forall i, Forall2 SetoidClass.equiv (map (coeff (Y i)) (seq n (S m))) (column i (coeffs_from sc m n rows x)).
Proof.
  induction m as [|m IH]; intros n rows x Lr Lx Hr Hx i; cbn [coeffs_from column map seq]; constructor;
    try (symmetry; apply Hx); [constructor|].
  apply IH; rewrite ?length_map; auto.
  - intros k Hk. rewrite map_map.
    rewrite (nth_indep _ _ (fst (next_coeff x n (SConst 0)))), (map_nth (fun s => fst (next_coeff x n s))) by (rewrite length_map; lia).
    apply next_coeff_valid; auto.
  - intros k. rewrite map_map. destruct (Nat.lt_ge_cases k d) as [Hk|Hk].
    + rewrite (nth_indep _ _ (sc n (snd (next_coeff x n (SConst 0))))), (map_nth (fun s => sc n (snd (next_coeff x n s)))) by (rewrite length_map; lia).
      rewrite sc_spec, (proj2 (next_coeff_valid x n _ _ Hx (Hr k Hk))). unfold coeff.
      rewrite <- vscale_mul, (Y_ode k n Hk). reflexivity.
    + rewrite nth_overflow by (rewrite length_map; lia). unfold coeff. rewrite Y_other, alg_zero by exact Hk. symmetry. apply vscale_vzero.
Qed.
End Table.
End Correct.

Section TaylorTable.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E}.
Context {C : Type} `{RawRingWithOpp (A := C)} (inj : C -> E) (sc : nat -> E -> E).
Hypothesis sc_spec : forall n x, sc n x == (inv_Sn n *: x)%V.

Theorem taylor_table_correct {d} (rhs : (PolyExpr C)^(S d)) N (y : E^(S d)) i : (i < S d)%nat ->
  Forall2 SetoidClass.equiv
    (taylor_coeffs_with (fun k c => (![k] *: c)%V) (taylor_list (poly_lie_deriv (vecp inj (S d) rhs)) (poly_comp1 i) N) y)
    (column i (taylor_table sc inj rhs N y)).
Proof.
  intros Hi. set (p := vecp inj (S d) rhs). set (phi := taylor_map (lie_deriv p) (eval_at y)).
  set (Y := fun i => phi (poly_comp1 i)).
  assert (Var : forall k n, (S d <= k)%nat -> Y k n == 0).
  { intros k n Hk. assert (Z : (poly_comp1 k : @mpoly E (S d)) == 0).
    { clear -Hk. revert k Hk. generalize (S d) as m. induction m as [|m IH]; intros [|k] Hk; try lia; try reflexivity.
      change ([poly_comp1 k : @mpoly E m] == (0 : @mpoly E (S m))). rewrite (IH k) by lia. rewrite <- (const_to_mpoly_zero m). exact (const_to_mpoly_zero (S m)). }
    pose proof (hom_proper (f := phi) _ _ Z n) as E1. pose proof (hom_zero (f := phi) n) as E2.
    unfold Y. etransitivity; [exact E1|exact E2]. }
  assert (T := coeffs_from_correct Y (d := S d) (fun i => phi (tuple_nth i p 0)) sc sc_spec
    ltac:(intros k n Hk; rewrite <- (pdiff0_nat (Y k) n); exact (proj1 (polynomial_solution_component p y k Hk) n)) Var N 0
    (map (init_state inj) (proj1_sig rhs)) (proj1_sig y)).
  specialize (T ltac:(rewrite length_map; exact (proj2_sig rhs)) (proj2_sig y)).
  assert (Tc : taylor_coeffs_with (fun k c => (![k] *: c)%V) (taylor_list (poly_lie_deriv p) (poly_comp1 i) N) y = map (coeff (Y i)) (seq 0 (S N))).
  { apply (nth_ext _ _ 0 0); [rewrite taylor_coeffs_with_length, taylor_list_length, length_map, length_seq; reflexivity|].
    intros k Hk. rewrite taylor_coeffs_with_length, taylor_list_length in Hk.
    rewrite taylor_coeffs_with_nth by (rewrite taylor_list_length; exact Hk).
    rewrite (nth_indep _ 0 (coeff (Y i) 0)), (map_nth (coeff (Y i))), seq_nth by (rewrite ?length_map, ?length_seq; exact Hk).
    rewrite rev_nth by (rewrite taylor_list_length; exact Hk). rewrite taylor_list_length.
    replace (S N - S k)%nat with (N - k)%nat by lia. rewrite taylor_list_nth by lia. reflexivity. }
  rewrite Tc. apply T; clear T Tc.
  - intros k Hk. rewrite (nth_indep _ _ (init_state inj (PVar 0))), (map_nth (init_state inj)) by (rewrite length_map, (proj2_sig rhs); exact Hk).
    assert (Pk : tuple_nth k p 0 = make_poly inj (S d) (tuple_nth k rhs (PVar 0))) by (apply tuple_map_nth; exact Hk).
    assert (Nk : nth k (proj1_sig rhs) (PVar 0) = tuple_nth k rhs (PVar 0)) by (destruct rhs; reflexivity).
    rewrite Pk, Nk.
    apply (init_state_valid Y inj phi); [|reflexivity].
    intros c. split; [apply const_to_mpoly_eval|]. intros n. unfold phi, taylor_map. rewrite Nat.iter_succ_r.
    assert (L0 : lie_deriv p (const_to_mpoly (S d) c) == 0).
    { unfold lie_deriv. apply sum_zero. intros j _. change (pdiff j (const_to_mpoly (S d) c)) with (poly_pdiff j (const_to_mpoly (S d) c)).
      rewrite poly_pdiff_const. apply mul0. }
    rewrite L0, (iter_zero (lie_deriv p)). unfold eval_at. rewrite zero_poly_eval. reflexivity.
  - intros k. destruct (Nat.lt_ge_cases k (S d)) as [Hk|Hk].
    + unfold coeff. change (![0] : CRcarrier CR) with (1 : CRcarrier CR). rewrite vscale1. symmetry.
      assert (Ny : nth k (proj1_sig y) 0 = tuple_nth k y 0) by (destruct y; reflexivity). rewrite Ny.
      apply (proj2 (polynomial_solution_component p y k Hk)).
    + rewrite nth_overflow by (rewrite (proj2_sig y); exact Hk). unfold coeff. rewrite Var, alg_zero by exact Hk. symmetry. apply vscale_vzero.
Qed.
End TaylorTable.
