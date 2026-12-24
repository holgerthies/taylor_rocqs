(* The Lie derivative, and formal solutions of ODEs by the Taylor map. *)
From Stdlib Require Import Psatz Arith List.
From Stdlib Require Import Setoid Classes.SetoidClass.
Require Import tuple algebra multiindex hurwitz.

(* The Lie derivative along y' = F(y): for a vector field F over a partial differential
   semiring, lie_deriv F p = sum_i F_i * pdiff i p is a derivation.  The polynomial
   instance is in polyivp.v. *)
Open Scope algebra_scope.

Section LieDerivative.
Context {P : Type} `{P_pdiff : PartialDifferentialRing (A := P)}.
Add Ring PRing : (ComSemiRingTheory (A := P)).
Context {d : nat}.

Definition lie_deriv (F : P^d) (p : P) : P := sum (fun i => F\_i * pdiff i p) d.

Lemma lie_deriv_derivation (F : P^d) : Derivation (lie_deriv F).
Proof.
  unfold lie_deriv; constructor.
  - intros p q Hpq; apply sum_ext; intros i _; rewrite Hpq; reflexivity.
  - intros p q; rewrite sum_plus; apply sum_ext; intros i _.
    rewrite pdiff_plus; ring.
  - intros p q; rewrite (mulC (sum _ d) q), !sum_mult, sum_plus.
    apply sum_ext; intros i _.
    rewrite pdiff_mult; ring.
  - apply sum_zero; intros i _; rewrite pdiff_one; apply mul0.
Qed.

(* the Lie derivative of the i-th variable v, i.e. pdiff i v = 1 and pdiff j v = 0 for
   j <> i, is the i-th component of F *)
Lemma lie_deriv_variable (F : P^d) v i : (i < d)%nat -> pdiff i v == 1 ->
  (forall j, (j < d)%nat -> j <> i -> pdiff j v == 0) -> lie_deriv F v == F\_i.
Proof.
  intros Hi H1 H0. unfold lie_deriv. rewrite (sum_single _ i); auto.
  - rewrite H1; ring.
  - intros j Hj N. rewrite H0; auto; ring.
Qed.
End LieDerivative.

(*
   Formal solutions of ODEs in differential algebra.
   An ODE  y' = F(y), y(0) = y0  is described algebraically by a
   differential semiring (R, D) and a semiring homomorphism eps : R -> K
   (for polynomials: the Lie derivative and evaluation at y0, polyivp.v).  A formal solution is a homomorphism
   phi : R -> hurwitz nat K into univariate Hurwitz series that commutes
   with the derivatives (D on R, the shift on series) and whose head is eps.
   We show that the Taylor map  p |-> (eps (D^n p))_n  is the unique formal
   solution.  In other words, Hurwitz series over K form the cofree
   differential semiring over K (Keigher).
*)
Open Scope algebra_scope.

(* Semiring homomorphisms. *)
Class SemiRingHom {R K : Type} `{SemiRing (A := R)} `{SemiRing (A := K)} (f : R -> K) := {
  hom_proper :: Proper (equiv ==> equiv) f;
  hom_zero : f 0 == 0;
  hom_one : f 1 == 1;
  hom_add : forall a b, f (a + b) == f a + f b;
  hom_mul : forall a b, f (a * b) == f a * f b
}.

(* Univariate Hurwitz series as the model of time series. *)
Section TimeSeries.
Context {K : Type} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).

(* value at time 0 *)
Definition hhead (a : H[nat, K]) : K := a 0%nat.

(* the derivative of a univariate Hurwitz series drops the first coefficient *)
Lemma pdiff0_nat (a : H[nat, K]) n : pdiff 0 a n == a (S n).
Proof.
  change (hurwitz_pdiff 0 a n == a (S n)). unfold hurwitz_pdiff.
  cbn [Nat.ltb Nat.leb idx_dim nat_IndexSet]. rewrite nat_add_unit. reflexivity.
Qed.

Lemma pdiff0_mul (f g : H[nat, K]) n :
  hurwitz_mul f g (S n) == hurwitz_mul (pdiff 0 f) g n + hurwitz_mul f (pdiff 0 g) n.
Proof.
  rewrite <- pdiff0_nat. pose proof (derivation_mul (D := pdiff 0) f g) as E.
  specialize (E n). exact E.
Qed.

#[global] Instance hhead_hom : SemiRingHom hhead.
Proof.
  constructor.
  - intros a b Hab; apply Hab.
  - reflexivity.
  - unfold hhead; simpl; destruct (Nat.eq_dec 0 0); [reflexivity|lia].
  - intros a b; reflexivity.
  - intros a b; unfold hhead; simpl; unfold hurwitz_mul; simpl; ring.
Qed.
End TimeSeries.

Section GeneralLeibniz.
Context {R : Type} `{R_semiRing : SemiRing (A := R)}.
Context (D : R -> R) `{D_derivation : !Derivation D}.

(* D^n (p * q) = sum_k C(n,k) D^k p * D^(n-k) q *)
Lemma general_leibniz n p q :
  Nat.iter n D (p * q)
  == hurwitz_mul (fun k => Nat.iter k D p) (fun k => Nat.iter k D q) n.
Proof.
  revert p q; induction n; intros p q.
  - unfold hurwitz_mul; simpl; rewrite !add0; reflexivity.
  - rewrite Nat.iter_succ_r, derivation_mul, (iter_add D), !IHn, pdiff0_mul.
    apply add_proper; unfold hurwitz_mul; apply wsum_ext; intros b c;
      rewrite !pdiff0_nat, Nat.iter_succ_r; reflexivity.
Qed.
End GeneralLeibniz.

(* The first coefficients D^n p, ..., D p, p of the Taylor map with eps the identity,
   highest order first, computed by iteration.  Only a map D is needed, so the solver
   can compute the list for polynomials over balls. *)
Section TaylorList.
Context {X : Type} (D : X -> X).

Fixpoint taylor_list (p : X) (n : nat) : list X :=
  match n with
  | O => p :: nil
  | S m => let l := taylor_list p m in D (hd p l) :: l
  end.

Lemma taylor_list_length p n : length (taylor_list p n) = S n.
Proof. induction n; simpl; auto. Qed.

(* the list of order n + k from the list l of order n *)
Fixpoint taylor_extend (p : X) (k : nat) (l : list X) : list X :=
  match k with
  | O => l
  | S k' => let l' := taylor_extend p k' l in D (hd p l') :: l'
  end.

Lemma taylor_extend_list p n k : taylor_extend p k (taylor_list p n) = taylor_list p (k + n).
Proof. induction k as [|k IH]; [reflexivity|]. cbn [taylor_extend Nat.add taylor_list]. rewrite IH. reflexivity. Qed.

Lemma taylor_list_skipn p n N : (N <= n)%nat -> skipn (n - N) (taylor_list p n) = taylor_list p N.
Proof.
  intros L. replace n with (N + (n - N))%nat at 2 by lia.
  induction (n - N)%nat as [|k IH]; [simpl; f_equal; lia|].
  replace (N + S k)%nat with (S (N + k)) by lia. simpl. auto.
Qed.

Lemma taylor_list_nth p n k q : (k <= n)%nat -> nth (n - k) (taylor_list p n) q = Nat.iter k D p.
Proof.
  revert k; induction n; intros k Hk.
  - replace k with 0%nat by lia. reflexivity.
  - destruct (Nat.eq_dec k (S n)) as [->|Hne].
    + rewrite Nat.sub_diag. simpl. f_equal.
      replace (hd p (taylor_list p n)) with (nth (n - n) (taylor_list p n) q)
        by (rewrite Nat.sub_diag; destruct n; reflexivity).
      apply IHn; lia.
    + replace (S n - k)%nat with (S (n - k)) by lia. apply IHn; lia.
Qed.

End TaylorList.

(* the coefficients eps p, eps (D p), ..., eps (D^n p) of the Taylor map, computed from
   the list; for any maps D and eps *)
Definition solution_coefficients {X K} (D : X -> X) (eps : X -> K) (p : X) (n : nat) : list K :=
  rev (map eps (taylor_list D p n)).

Lemma solution_coefficients_nth {X K} (D : X -> X) (eps : X -> K) p n k c : (k <= n)%nat ->
  nth k (solution_coefficients D eps p n) c = eps (Nat.iter k D p).
Proof.
  intros Hk. unfold solution_coefficients.
  rewrite rev_nth by (rewrite length_map, taylor_list_length; lia).
  rewrite length_map, taylor_list_length. replace (S n - S k)%nat with (n - k)%nat by lia.
  rewrite (nth_indep _ c (eps p)) by (rewrite length_map, taylor_list_length; lia).
  rewrite map_nth. f_equal. apply taylor_list_nth; exact Hk.
Qed.

(* a relation preserved by the maps is preserved by the lists *)
Lemma taylor_list_rel {X Y} (D : X -> X) (E : Y -> Y) (Rel : X -> Y -> Prop) p q n :
  (forall a b, Rel a b -> Rel (D a) (E b)) -> Rel p q -> Forall2 Rel (taylor_list D p n) (taylor_list E q n).
Proof.
  intros HD Hpq. induction n; simpl; constructor; auto.
  apply HD. destruct IHn; simpl; auto.
Qed.

Section FormalSolution.
Context {R K : Type} `{R_semiRing : SemiRing (A := R)} `{K_semiRing : SemiRing (A := K)}.
Add Ring KRing : (ComSemiRingTheory (A := K)).
Context (D : R -> R) `{D_derivation : !Derivation D}.
Context (eps : R -> K) `{eps_hom : !SemiRingHom eps}.

(* phi is a homomorphism of differential semirings with initial value eps *)
Record formal_solution (phi : R -> H[nat, K]) : Prop := {
  solution_hom : SemiRingHom phi;
  solution_deriv : forall p, phi (D p) == pdiff 0 (phi p);
  solution_head : forall p, hhead (phi p) == eps p
}.

(* the Taylor coefficients (with factorials) of the solution *)
Definition taylor_map (p : R) : H[nat, K] := fun n => eps (Nat.iter n D p).

Lemma hom_ntimes k x : eps (ntimes k x) == ntimes k (eps x).
Proof. induction k; simpl; [apply hom_zero | rewrite hom_add, IHk; reflexivity]. Qed.

Lemma hom_wsum {J} (l : list (J * J * nat)) g :
  eps (wsum l g) == wsum l (fun b c => eps (g b c)).
Proof.
  induction l as [|[[b c] k] l IH]; simpl; [apply hom_zero|].
  rewrite hom_add, hom_ntimes, IH; reflexivity.
Qed.

#[global] Instance taylor_map_hom : SemiRingHom taylor_map.
Proof.
  unfold taylor_map; constructor.
  - intros p q Hpq n; rewrite Hpq; reflexivity.
  - intros n; simpl; rewrite (iter_zero D), hom_zero; reflexivity.
  - intros [|n]; simpl.
    + apply hom_one.
    + change (eps (Nat.iter (S n) D 1) == 0).
      rewrite Nat.iter_succ_r, derivation_one, (iter_zero D), hom_zero.
      reflexivity.
  - intros p q n; simpl; rewrite (iter_add D); apply hom_add.
  - intros p q n; simpl; rewrite (general_leibniz D); unfold hurwitz_mul; rewrite hom_wsum.
    apply wsum_ext; intros; apply hom_mul.
Qed.

(* solution_coefficients computes the Taylor map *)
Lemma solution_coefficients_taylor_map p n k c : (k <= n)%nat ->
  nth k (solution_coefficients D eps p n) c == taylor_map p k.
Proof. intros Hk. rewrite solution_coefficients_nth by exact Hk. reflexivity. Qed.

(* existence *)
Theorem taylor_map_formal_solution : formal_solution taylor_map.
Proof.
  constructor.
  - exact taylor_map_hom.
  - intros p n; rewrite pdiff0_nat; unfold taylor_map; rewrite Nat.iter_succ_r; reflexivity.
  - intros p; reflexivity.
Qed.

(* uniqueness: only the commutation with D and the head are needed *)
Theorem formal_solution_unique phi :
  formal_solution phi -> forall p, phi p == taylor_map p.
Proof.
  intros [_ Hderiv Hhead] p n; revert p; induction n; intros p.
  - apply Hhead.
  - unfold taylor_map; rewrite Nat.iter_succ_r.
    rewrite <- pdiff0_nat, <- (Hderiv p n); apply IHn.
Qed.
End FormalSolution.
