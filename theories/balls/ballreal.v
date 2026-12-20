(* Trajectories of polynomial IVPs as constructive reals.

   The derivative polynomials are computed once over rationals in lowest terms (Qr).
   Mapped to balls, they enclose the derivative polynomials over any archimedean
   field (enclosure_data), so by run_sound (ballstep.v) every ball run encloses the
   framework trajectory real_run.  A point of the trajectory is a BReal (breal.v)
   whose ball k is the ball of a run at a precision w >= k, rounded to precision k,
   or, if no run gives a small enough ball, a ball of the framework value itself.
   Either way the framework value lies in the ball, so the value of the point is the
   framework value without any assumption on the ball computation (point_spec). *)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib.Reals Require Import ConstructiveCauchyReals ConstructiveCauchyAbs ConstructiveRcomplete.
From Stdlib.Reals.Abstract Require Import ConstructiveReals ConstructiveMinMax.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import qpower algebra archimedean tuple polynomial polyivp liederiv formalsolution coqreals.
Require Import transfer ball ballstep breal brealcr.
Import ListNotations.

(* rationals kept in lowest terms, so that the coefficients stay small *)
Record Qr := mkQr { qr : Q }.
#[local] Instance Qr_setoid : Setoid Qr.
Proof. exists (@eq Qr). split; auto. intros a b c -> ->; auto. Defined.
#[local] Instance Qr_rawRing : @RawRing Qr _ :=
  {| zero := mkQr 0; one := mkQr 1;
     add := fun a b => mkQr (Qred (QArith_base.Qplus (qr a) (qr b)));
     mul := fun a b => mkQr (Qred (QArith_base.Qmult (qr a) (qr b))) |}.
#[local] Instance Qr_rawRingWithOpp : @RawRingWithOpp Qr _ _ :=
  {| opp := fun a => mkQr (QArith_base.Qopp (qr a)) |}.
#[local] Instance Qr_rawFieldOps : @RawFieldOps Qr _ _ _ :=
  {| inject_Q := fun q => mkQr (Qred q); abs := fun a => mkQr (Qabs (qr a));
     max := fun a b => mkQr (Qmax (qr a) (qr b)); inv_approx := fun a => mkQr (Qinv (qr a));
     upper := fun a => Z.to_nat (Qceiling (qr a)) |}.

(* coefficientwise map of multivariate polynomials *)
Fixpoint mpoly_map {X Y} (g : X -> Y) {n} : @mpoly X n -> @mpoly Y n :=
  match n return @mpoly X n -> @mpoly Y n with
  | O => g
  | S n => map (mpoly_map g)
  end.

Lemma mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n p q :
  (forall a b, R a b -> S b (g a)) -> mrel R n p q -> mrel S n q (mpoly_map g p).
Proof.
  intros G. revert p q. induction n; simpl; auto.
  intros p q F. induction F; simpl; constructor; auto.
Qed.

Lemma Forall2_mrel_map {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (g : X -> Z) n l l' :
  (forall a b, R a b -> S b (g a)) -> Forall2 (mrel R n) l l' ->
  Forall2 (mrel S n) l' (map (mpoly_map g) l).
Proof. intros G F. induction F; constructor; auto. apply (mrel_map R); auto. Qed.

Section QrTransfer.
Local Open Scope algebra_scope.
Context `{R : ConstructiveReals}.
Local Notation A := (CRcarrier R).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Definition RQr (q : Qr) (a : A) := SetoidClass.equiv a (inject_Q (qr q)).

Lemma RQr0 : RQr 0 0.
Proof. unfold RQr. simpl. rewrite Q0. reflexivity. Qed.
Lemma RQr1 : RQr 1 1.
Proof. unfold RQr. simpl. rewrite Q1. reflexivity. Qed.
Lemma RQr_add a b a' b' : RQr a b -> RQr a' b' -> RQr (a + a') (b + b').
Proof.
  unfold RQr. intros -> ->. cbn [qr add mul Qr_rawRing]. rewrite Qred_correct, archimedean.Qplus. reflexivity.
Qed.
Lemma RQr_mul a b a' b' : RQr a b -> RQr a' b' -> RQr (a * a') (b * b').
Proof.
  unfold RQr. intros -> ->. cbn [qr add mul Qr_rawRing]. rewrite Qred_correct, archimedean.Qmult. reflexivity.
Qed.

Lemma make_poly_rel n (p : PolyExpr) : mrel RQr n (make_poly (A := Qr) n p) (make_poly (A := A) n p).
Proof.
  destruct (mrel_ops RQr RQr0 RQr1 RQr_add RQr_mul n) as [Z [O [Ad M]]].
  assert (Cm : mrel RQr n (const_to_mpoly n (opp 1)) (const_to_mpoly n (opp 1))).
  { apply const_to_mpoly_rel. unfold RQr. cbn [qr opp Qr_rawRingWithOpp one Qr_rawRing]. rewrite archimedean.Qneg, Q1. reflexivity. }
  induction p; cbn [make_poly PolyExpr_rect]; auto.
  - apply const_to_mpoly_rel. unfold RQr. simpl. rewrite Qred_correct. reflexivity.
  - apply (poly_comp1_rel RQr RQr0 RQr1 RQr_add RQr_mul).
  - induction n0; simpl; auto.
Qed.

Variable w : Z.
Hypothesis w0 : (0 <= w)%Z.

Definition bQr (q : Qr) := of_Q w (qr q).

Lemma RQr_inb q a : RQr q a -> inb w a (bQr q).
Proof.
  unfold RQr, bQr. intros E. destruct (inb_of_Q w w0 (qr q)) as [E0 N]. split; auto.
  unfold near in *. rewrite E. auto.
Qed.

Variable d : nat.
Variable rhs : PolyExpr^(S d).
Variable Nmax : nat.

Definition ball_rhs := tuple_map (mpoly_map bQr) (vecp (A := Qr) (S d) rhs).
Definition ball_Fis (F : (list (@mpoly Qr (S d)))^(S d)) := tuple_map (map (mpoly_map bQr)) F.

Lemma enclosure_data :
  encl d (vecp (A := A) (S d) rhs) Nmax w ball_rhs (ball_Fis (taylor_lists (vecp (S d) rhs) Nmax)).
Proof.
  assert (P : trel (mrel RQr (S d)) (vecp (A := Qr) (S d) rhs) (vecp (A := A) (S d) rhs)).
  { intros i Hi a b. unfold vecp.
    rewrite (tuple_map_nth _ _ _ _ (PConst 0%Q)), (tuple_map_nth _ _ _ _ (PConst 0%Q)); auto.
    apply make_poly_rel. }
  split.
  - intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (0 : @mpoly Qr (S d))); auto.
    apply (mrel_map RQr); [apply RQr_inb|]. apply P; auto.
  - intros i Hi. unfold ball_Fis, taylor_lists. rewrite (tuple_map_nth _ _ _ _ ([] : list (@mpoly Qr (S d)))); auto.
    destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ 0), T; auto.
    apply (Forall2_mrel_map RQr (inb w) bQr (S d)); [apply RQr_inb|].
    apply (lie_taylor_list_rel RQr RQr0 RQr1 RQr_add RQr_mul d _ _ Nmax i P).
Qed.
End QrTransfer.


(* the derivative polynomials of an IVP up to order Nmax, computed once, and the initial
   value as a vector of reals *)
Record ivp_data {d} (ivp : APIVP (d := S d)) (Nmax : nat) := {
  Fis : (list (@mpoly Qr (S d)))^(S d);
  Fis_ok : Fis = taylor_lists (vecp (A := Qr) (S d) ivp.(ivp_rhs)) Nmax;
  start : BReal^(S d) }.
Arguments Fis {d ivp Nmax}.
Arguments Fis_ok {d ivp Nmax}.
Arguments start {d ivp Nmax}.

(* the rational initial value of the IVP *)
Definition rational_start {d} (ivp : APIVP (d := S d)) : BReal^(S d) := tuple_map cinject_Q ivp.(ivp_y0).

Definition prepare {d} (ivp : APIVP (d := S d)) Nmax : ivp_data ivp Nmax :=
  {| Fis := taylor_lists (vecp (A := Qr) (S d) ivp.(ivp_rhs)) Nmax; Fis_ok := eq_refl; start := rational_start ivp |}.

(* the same IVP from the real initial value y0 *)
Definition with_start {d} {ivp : APIVP (d := S d)} {Nmax} (D : ivp_data ivp Nmax) (y0 : BReal^(S d)) : ivp_data ivp Nmax :=
  {| Fis := Fis D; Fis_ok := Fis_ok D; start := y0 |}.

(* the initial balls at precision w *)
Definition ball_y0 {d} {ivp : APIVP (d := S d)} {Nmax} (D : ivp_data ivp Nmax) w : ball^(S d) :=
  tuple_map (fun x => bs x (Z.to_nat w)) (start D).

(* For the bound wmax on the precision, g guard bits keep the rounding and the truncation
   error of a step of size h below h 2^-g, and the runs start at precision 20 + g.  Runs at
   precision w use Taylor polynomials of order (w - 20)/2 + 6 (at most Nmax), so that the
   truncation error of a step falls with the precision as the rounding error does *)
Definition wc := 20%Z.
Definition guard (wmax : Z) := Z.max 0 ((wmax - wc) / 4).
Definition wstart (wmax : Z) := (wc + guard wmax)%Z.
Definition order Nmax w := Nat.min (Nat.max 1 (Z.to_nat ((w - 20) / 2 + 6))) Nmax.

Lemma order_le Nmax w : (order Nmax w <= Nmax)%nat.
Proof. unfold order. lia. Qed.

Section Runs.
Context {d : nat} {ivp : APIVP (d := S d)} {Nmax : nat} (D : ivp_data ivp Nmax).

(* all steps ss at precision w with order N *)
Definition brun w N ss :=
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)) N ss (ball_y0 D w).

(* the truncation error bound of a step of size 2^-s, with weight exponent k and step
   radius r (ballstep.v) *)
Definition trunc N k r s : Q := qpow 2 k * (2 * qpow (r * Qmake 1 (Z.to_pos (Z.shiftl 1 s))) (S N)).

(* a step of size h = 2^-s that also keeps the rounding error (s + g <= w) and the
   truncation error below h 2^-g, and has h <= 2^-(g/4); it is the step of ballstep.v
   if it succeeds *)
Definition gstep w g N s (y : ball^(S d)) : option (ball^(S d)) :=
  let p := ball_rhs w d ivp.(ivp_rhs) in
  let k := weight_exp w y in
  if (Z.leb (g / 4) s && Z.leb (s + g) w && Qle_bool (trunc N k (radius w k p y) s) (Qmake 1 (Z.to_pos (Z.shiftl 1 (s + g)))))%bool
  then step w p (ball_Fis w d D.(Fis)) N s y else None.

Fixpoint grun w g N (ss : list Z) (y : ball^(S d)) : option (ball^(S d)) :=
  match ss with [] => Some y | s :: ss' =>
    match gstep w g N s y with Some y' => grun w g N ss' y' | None => None end end.

Lemma grun_run w g N ss : forall y r, grun w g N ss y = Some r ->
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)) N ss y = Some r.
Proof.
  induction ss as [|s ss IH]; intros y r E; [exact E|]. cbn [grun] in E. cbn [run].
  unfold gstep in E. destruct andb; [|discriminate].
  destruct step; [apply IH; exact E|discriminate].
Qed.

Lemma grun_snoc w g N ss s y :
  grun w g N (ss ++ [s]) y = match grun w g N ss y with Some y' => gstep w g N s y' | None => None end.
Proof.
  revert y. induction ss as [|s' ss IH]; intros y; cbn [app grun]; [destruct gstep; reflexivity|].
  destruct (gstep w g N s' y); [apply IH|reflexivity].
Qed.

(* the smallest s' >= s, up to s + n, with trunc <= 2^-(s' + g) *)
Fixpoint shrink g N k r (s : Z) (n : nat) : Z :=
  match n with O => s | S n' =>
    if Qle_bool (trunc N k r s) (Qmake 1 (Z.to_pos (Z.shiftl 1 (s + g)))) then s
    else shrink g N k r (s + 1) n' end.

(* the step sizes until time T, from time n 2^-w at precision w: at most k steps and
   precision at most wmax, and f bounds the steps and the raises of the precision
   together.  Each step is the largest that gstep allows at y.  When it needs more
   precision, the precision is raised by 4 and the steps so far are run again; if that
   run fails, the steps start again from time 0 with k0 steps.  The result is the
   precision and the steps. *)
Fixpoint steps (T : Q) (k0 : nat) (wmax g : Z) (f k : nat) (w : Z) (rss : list Z) (n : Z)
  (y : ball^(S d)) : Z * list Z :=
  match f, k with
  | O, _ | _, O => (w, rev rss)
  | S f', S k' =>
    if Qle_bool T (n # Z.to_pos (Z.shiftl 1 w)) then (w, rev rss) else
    let kw := weight_exp w y in
    let r := radius w kw (ball_rhs w d ivp.(ivp_rhs)) y in
    let s := shrink g (order Nmax w) kw r (Z.max (g / 4) (Z.log2_up (Qceiling (4 * (r + 1))%Q))) (Z.to_nat wmax) in
    if Z.leb (s + g) w then
      match gstep w g (order Nmax w) s y with
      | Some y' => steps T k0 wmax g f' k' w (s :: rss) (n + Z.shiftl 1 (w - s)) y'
      | None => (w, rev rss) end
    else if Z.ltb wmax (w + 4) then (w, rev rss) else
      match grun (w + 4) g (order Nmax (w + 4)) (rev rss) (ball_y0 D (w + 4)) with
      | Some y' => steps T k0 wmax g f' (S k') (w + 4) rss (Z.shiftl n 4) y'
      | None => steps T k0 wmax g f' k0 (w + 4) [] 0 (ball_y0 D (w + 4)) end
  end.

Definition time (ss : list Z) : Q :=
  Qred (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q ss 0%Q).

(* the precision and the steps until time T, with at most k steps (after the last
   restart) and precision at most wmax *)
Definition choose_steps T k wmax : Z * list Z :=
  let w0 := wstart wmax in
  steps T k wmax (guard wmax) (S (Z.to_nat (wmax - w0)) * S k) k w0 [] 0 (ball_y0 D w0).

(* the steps of choose_steps run at its precision *)
Lemma steps_grun T k0 wmax g f : forall k w rss n y, (0 <= w)%Z -> (0 <= g)%Z ->
  grun w g (order Nmax w) (rev rss) (ball_y0 D w) = Some y ->
  let '(w', ss) := steps T k0 wmax g f k w rss n y in
  (0 <= w')%Z /\ grun w' g (order Nmax w') ss (ball_y0 D w') <> None.
Proof.
  induction f as [|f IH]; intros k w rss n y W G E; cbn [steps];
    [destruct k; split; auto; rewrite E; discriminate|].
  destruct k as [|k]; [split; auto; rewrite E; discriminate|].
  destruct Qle_bool; [split; auto; rewrite E; discriminate|].
  cbv zeta. set (s := shrink _ _ _ _ _ _).
  destruct (Z.leb (s + g) w).
  - destruct (gstep w g (order Nmax w) s y) as [y'|] eqn:S'; [|split; auto; rewrite E; discriminate].
    apply IH; auto. cbn [rev]. rewrite grun_snoc, E. exact S'.
  - destruct (Z.ltb wmax (w + 4)); [split; auto; rewrite E; discriminate|].
    destruct (grun (w + 4) g (order Nmax (w + 4)) (rev rss) (ball_y0 D (w + 4))) as [y'|] eqn:R.
    + apply IH; auto; lia.
    + apply IH; auto; lia.
Qed.

Lemma choose_steps_grun T k wmax : let '(w, ss) := choose_steps T k wmax in
  (0 <= w)%Z /\ grun w (guard wmax) (order Nmax w) ss (ball_y0 D w) <> None.
Proof.
  unfold choose_steps. apply steps_grun; [unfold wstart, guard, wc; lia|unfold guard; lia|reflexivity].
Qed.

Definition small w (b : ball) n :=
  Qle_bool (Qmake (e b) (Z.to_pos (Z.shiftl 1 w))) (2 ^ (n - 2)).

(* the run at the first precision w, w doubled at most fuel times, after which all
   radii are <= 2^(n-2) *)
Fixpoint approx ss (n w : Z) (fuel : nat) : option (Z * ball^(S d)) :=
  match brun w (order Nmax w) ss with
  | Some r =>
    if forallb (fun b => small w b n) (proj1_sig r) then Some (w, r)
    else match fuel with O => None | S f => approx ss n (2 * w) f end
  | None => match fuel with O => None | S f => approx ss n (2 * w) f end
  end.

Lemma approx_spec ss n fuel : forall w w' r, (0 <= w)%Z -> approx ss n w fuel = Some (w', r) ->
  (0 <= w')%Z /\ brun w' (order Nmax w') ss = Some r.
Proof.
  induction fuel as [|f IH]; intros w w' r W E; simpl in E;
    destruct (brun w (order Nmax w) ss) as [r'|] eqn:R; try destruct forallb;
    try discriminate; try (injection E as <- <-; auto); apply (IH (2 * w)%Z); auto; lia.
Qed.
End Runs.

Section Point.
Context {d : nat} {ivp : APIVP (d := S d)} {Nmax : nat} (D : ivp_data ivp Nmax) (wp : nat) (ss : list Z).

(* the framework runs over the ball reals BR *)
Definition pA : (@mpoly BR (S d))^(S d) := vecp (S d) ivp.(ivp_rhs).
Definition y0A : BR^(S d) := start D.

Lemma encl_D w (w0 : (0 <= w)%Z) :
  encl d pA Nmax w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)).
Proof. rewrite (Fis_ok D). apply enclosure_data; auto. Qed.

Lemma y0_inb w (w0 : (0 <= w)%Z) : trel (inb w) y0A (ball_y0 D w).
Proof.
  intros i Hi a b. unfold y0A, ball_y0.
  rewrite (tuple_map_nth _ _ _ _ czero), (tuple_nth_indep _ i a czero); auto. apply inb_toC.
  pose proof (contains_toC (tuple_nth i (start D) czero) (Z.to_nat w)) as C. rewrite Z2Nat.id in C; auto.
Qed.

(* for a rational start, y0A is the initial value of the IVP *)
Lemma y0A_rational : start D = rational_start ivp ->
  forall i, (i < S d)%nat -> tuple_nth i y0A 0 == inject_Q (tuple_nth i ivp.(ivp_y0) 0%Q).
Proof.
  intros E i Hi. unfold y0A, rational_start in *. rewrite E.
  rewrite (tuple_map_nth _ _ _ _ 0%Q); auto. reflexivity.
Qed.

Lemma wp0 : (0 <= Z.of_nat wp)%Z. Proof. lia. Qed.

(* the framework trajectory after the steps ss; the run at precision wp supplies the proofs
   that the steps are inside the domain of the framework solution *)
Definition z : BR^(S d) :=
  real_run d pA Nmax (Z.of_nat wp) wp0 _ _ (order Nmax (Z.of_nat wp)) (order_le _ _) (encl_D (Z.of_nat wp) wp0) ss y0A (ball_y0 D (Z.of_nat wp)) (y0_inb (Z.of_nat wp) wp0).

Lemma z_inb w N r : (0 <= w)%Z -> (N <= Nmax)%nat -> brun D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss <> None ->
  brun D w N ss = Some r -> trel (inb w) z r.
Proof.
  intros W HN Hc E.
  apply (run_sound d pA Nmax (Z.of_nat wp) wp0 _ _ (order Nmax (Z.of_nat wp)) (order_le _ _) (encl_D (Z.of_nat wp) wp0) w W _ _ N HN (encl_D w W)
           ss y0A _ (y0_inb (Z.of_nat wp) wp0) _ r (y0_inb w W)); auto.
Qed.

Definition zi i := tuple_nth i z (inject_Q 0).

(* ball k of component i: the ball of the run at the first precision w >= k at which
   all radii are <= 2^(w-k-2) (approx), rounded to precision k; if there is none, a ball
   of the framework value itself *)
Definition point_ball i (k : nat) : ball :=
  match approx D ss (- Z.of_nat k) (Z.max 16 (20 + Z.of_nat k)) 6 with
  | Some (w, r) => let b := tuple_nth i r bzero in
    if Z.leb (Z.of_nat k) w && Z.leb 0 (e b) && Z.leb (e b) (Z.shiftl 1 (w - Z.of_nat k))
    then round (Z.to_nat (w - Z.of_nat k)) b else ofC_ball (toC (zi i)) k
  | None => ofC_ball (toC (zi i)) k
  end.

Lemma point_ball_e i k : (0 <= e (point_ball i k) <= 4)%Z.
Proof.
  unfold point_ball. destruct approx as [[w r]|]; [|apply ofC_e].
  destruct (Z.leb_spec (Z.of_nat k) w), (Z.leb_spec 0 (e (tuple_nth i r bzero))),
    (Z.leb_spec (e (tuple_nth i r bzero)) (Z.shiftl 1 (w - Z.of_nat k))); cbn [andb]; try apply ofC_e.
  apply round_e; auto. rewrite pw_spec, Z2Nat.id, <- Z.shiftl_1_l by lia. lia.
Qed.

Lemma point_ball_in i (Hi : (i < S d)%nat) (Hc : brun D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss <> None) :
  contains (toC (zi i)) (point_ball i).
Proof.
  intros k. unfold point_ball.
  destruct (approx D ss (- Z.of_nat k) (Z.max 16 (20 + Z.of_nat k)) 6) as [[w r]|] eqn:A; [|apply ofC_in].
  destruct (Z.leb_spec (Z.of_nat k) w) as [K|]; cbn [andb]; [|apply ofC_in].
  destruct (Z.leb 0 (e (tuple_nth i r bzero))), (Z.leb (e (tuple_nth i r bzero)) _); cbn [andb]; try apply ofC_in.
  destruct (approx_spec D ss (- Z.of_nat k) 6 (Z.max 16 (20 + Z.of_nat k)) w r (ltac:(lia)) A) as [W R].
  pose proof (z_inb w (order Nmax w) r W (ltac:(unfold order; lia)) Hc R i Hi (inject_Q 0) bzero) as N. apply inb_toC in N.
  apply inb_round. rewrite Nat2Z.inj_add, Z2Nat.id by lia. replace (Z.of_nat k + (w - Z.of_nat k))%Z with w by lia.
  exact N.
Qed.

Lemma point_ball_overlap i (Hi : (i < S d)%nat) rc (E : brun D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss = Some rc) k l :
  QArith_base.Qle (Qabs (ball_center k (point_ball i k) - ball_center l (point_ball i l)))
    (ball_radius k (point_ball i k) + ball_radius l (point_ball i l)).
Proof. apply (overlap_of (toC (zi i))). apply point_ball_in; auto. rewrite E. discriminate. Qed.

(* the record is built from lemmas about point_ball only, so that vm_compute, which
   evaluates all arguments, does not compute the framework value zi i *)
Definition point_at i (Hi : (i < S d)%nat) (o : option (ball^(S d))) :
  brun D (Z.of_nat wp) (order Nmax (Z.of_nat wp)) ss = o -> BReal :=
  match o with
  | Some rc => fun E => let mb := (Z.abs (m (point_ball i 0%nat)) + 8)%Z in
      mkBReal (point_ball i) mb (eq_refl mb) (point_ball_e i) (point_ball_overlap i Hi rc E)
  | None => fun _ => zi i
  end.

Lemma point_at_spec i Hi o E : (point_at i Hi o E : BR) == zi i.
Proof.
  destruct o as [rc|]; [|reflexivity]. apply (proj2 (req_iff _ _)). change (beq (point_at i Hi (Some rc) E) (zi i)). apply (proj2 (beq_toC _ _)). apply toC_contains. apply point_ball_in; auto. rewrite E. discriminate.
Qed.

(* component i of the trajectory after the steps ss *)
Definition point (i : nat) : BReal :=
  match lt_dec i (S d) with
  | left Hi => point_at i Hi _ eq_refl
  | right _ => zi i
  end.

(* the point is the framework solution after the steps ss *)
Lemma point_spec i : (point i : BR) == zi i.
Proof.
  unfold point. destruct (lt_dec i (S d)) as [Hi|]; [apply point_at_spec|reflexivity].
Qed.
End Point.

(* the times and the components after 0, 1, ..., all of the steps ss, which run at
   precision wp *)
Definition points {d} {ivp : APIVP (d := S d)} {Nmax} (D : ivp_data ivp Nmax) wp (ss : list Z)
  : list (Q * list BReal) :=
  map (fun n => let ss' := firstn n ss in (time ss', map (point D wp ss') (List.seq 0 (S d))))
      (List.seq 0 (S (length ss))).

(* the trajectory until time T, with at most k steps and precision at most wmax *)
Definition trajectory {d} {ivp : APIVP (d := S d)} {Nmax} (D : ivp_data ivp Nmax) (T : Q) (k : nat) (wmax : Z)
  : list (Q * list BReal) :=
  let '(w, ss) := choose_steps D T k wmax in points D (Z.to_nat w) ss.

(* only the last point *)
Definition endpoint {d} {ivp : APIVP (d := S d)} {Nmax} (D : ivp_data ivp Nmax) (T : Q) (k : nat) (wmax : Z)
  : Q * list BReal :=
  let '(w, ss) := choose_steps D T k wmax in (time ss, map (point D (Z.to_nat w) ss) (List.seq 0 (S d))).

(* the data from derivative polynomials F computed beforehand with
     Definition F := Eval vm_compute in Fis (prepare ivp Nmax).
   the VM checks that F is the result of prepare *)
Abbreviation checked_data F ivp Nmax :=
  (Build_ivp_data _ ivp Nmax F (@eq_refl _ F <: F = Fis (prepare ivp Nmax)) (rational_start ivp)).

(* a run reaches time T: it takes a step, and its steps add up to at least T.  Checked by
   vm_compute as reaches T (snd (choose_steps D T k wmax)) = true, which runs choose_steps once *)
Definition reaches (T : Q) (ss : list Z) : bool := (Nat.ltb 0 (length ss) && Qle_bool T (time ss))%bool.

Lemma reaches_spec T ss : reaches T ss = true -> (0 < length ss)%nat /\ (T <= time ss)%Q.
Proof. unfold reaches. intros E. apply andb_prop in E as [L R]. split; [apply Nat.ltb_lt, L|apply Qle_bool_iff, R]. Qed.
