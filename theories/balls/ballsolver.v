(* The ball solver for polynomial IVPs y' = p(y), y(0) = y0 with coefficients in an exact
   ring C, over a complete normed algebra E, on a ball type Bt (algebraball.v).

   C gives the values c_val : C -> E and enclosing balls c_ball w : C -> Bt, and bt_of w
   encloses a value of E in a ball at precision w.  The derivative polynomials are
   computed once over C (prepare) and mapped to balls at each precision; they enclose
   the derivative polynomials over E (enclosure_data).  The steps of the solver are chosen
   by gstep / steps / choose_steps on balls only. *)
From Stdlib Require Import ZArith QArith Qround Qabs Qminmax Qpower List Psatz.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import qpower algebra archimedean tuple polynomial polyivp liederiv formalsolution coqreals.
Require Import normedspace normedalgebra transfer ball algebraball ballstep.
Import ListNotations.

(* the coefficients of C as elements of E and as balls *)
Class CoeffVal (C E : Type) := c_val : C -> E.
Class CoeffBall (C Bt : Type) := c_ball : Z -> C -> Bt.

(* balls enclosing elements of E *)
Class BallApprox (E Bt : Type) := bt_of : Z -> E -> Bt.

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


Section Sound.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt} `{BA : !BallApprox E Bt}.

(* c_val is a ring homomorphism and the balls enclose the values *)
Class CoeffsSound := {
  c_val0 : c_val 0 == 0;
  c_val1 : c_val 1 == 1;
  c_val_add a b : c_val (a + b) == c_val a + c_val b;
  c_val_mul a b : c_val (a * b) == c_val a * c_val b;
  c_ball_inb w : (0 <= w)%Z -> forall c, inbE w (c_val c) (c_ball w c) }.

Class ApproxSound := bt_of_inb w : (0 <= w)%Z -> forall x, inbE w x (bt_of w x).
End Sound.

(* the derivative polynomials of an IVP up to order Nmax, computed once over C, and the
   initial value in E *)
Record ivp_data {C : Type} `{RawRingWithOpp (A := C)} {E : Type} {d} (ivp : APIVP (C := C) (d := S d)) (Nmax : nat) := {
  Fis : (list (@mpoly C (S d)))^(S d);
  Fis_ok : Fis = taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) Nmax;
  start : E^(S d) }.
Arguments Fis {C _ _ _ E d ivp Nmax}.
Arguments Fis_ok {C _ _ _ E d ivp Nmax}.
Arguments start {C _ _ _ E d ivp Nmax}.

Section Data.
Context {C : Type} `{RawRingWithOpp (A := C)} {E Bt : Type} `{CV : CoeffVal C E} `{CB : CoeffBall C Bt} `{BA : BallApprox E Bt}.

Definition prepare {d} (ivp : APIVP (C := C) (d := S d)) Nmax : ivp_data (E := E) ivp Nmax :=
  {| Fis := taylor_lists (vecp (fun c : C => c) (S d) ivp.(ivp_rhs)) Nmax; Fis_ok := eq_refl;
     start := tuple_map c_val ivp.(ivp_y0) |}.

(* the same IVP from the initial value y0 *)
Definition with_start {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) (y0 : E^(S d)) : ivp_data ivp Nmax :=
  {| Fis := Fis D; Fis_ok := Fis_ok D; start := y0 |}.

(* the initial balls, the right-hand side and the derivative polynomials at precision w *)
Definition ball_y0 {d} {ivp : APIVP (C := C) (d := S d)} {Nmax} (D : ivp_data (E := E) ivp Nmax) w : Bt^(S d) :=
  tuple_map (bt_of w) (start D).
Definition ball_rhs w d (rhs : (PolyExpr C)^(S d)) : (@mpoly Bt (S d))^(S d) :=
  tuple_map (mpoly_map (c_ball w)) (vecp (fun c : C => c) (S d) rhs).
Definition ball_Fis w d (F : (list (@mpoly C (S d)))^(S d)) : (list (@mpoly Bt (S d)))^(S d) :=
  tuple_map (map (mpoly_map (c_ball w))) F.
End Data.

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


(* the balls enclose the polynomials over E *)
Section Enclosure.
Context `{CR : ConstructiveReals}.
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}.
Context {C : Type} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt} `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
Local Open Scope algebra_scope.

Definition Rv (c : C) (x : E) := SetoidClass.equiv x (c_val c).

Lemma Rv_ops : Rv 0 0 /\ Rv 1 1 /\ (forall a b a' b', Rv a b -> Rv a' b' -> Rv (a + a') (b + b')) /\
  (forall a b a' b', Rv a b -> Rv a' b' -> Rv (a * a') (b * b')).
Proof.
  unfold Rv. split; [|split; [|split]].
  - rewrite c_val0. reflexivity.
  - rewrite c_val1. reflexivity.
  - intros a b a' b' -> ->. rewrite c_val_add. reflexivity.
  - intros a b a' b' -> ->. rewrite c_val_mul. reflexivity.
Qed.

Variables (w : Z) (w0 : (0 <= w)%Z) (d : nat) (rhs : (PolyExpr C)^(S d)) (Nmax : nat).

(* the right-hand side over E *)
Definition pE : (@mpoly E (S d))^(S d) := vecp c_val (S d) rhs.

Lemma enclosure_data :
  encl d pE Nmax w (ball_rhs w d rhs) (ball_Fis w d (taylor_lists (vecp (fun c : C => c) (S d) rhs) Nmax)).
Proof.
  destruct Rv_ops as [R0 [R1 [Radd Rmul]]].
  assert (Rb : forall c x, Rv c x -> inbE w x (c_ball w c))
    by (intros c x E'; apply (inbE_proper w (c_val c)); [symmetry; exact E'|apply c_ball_inb, w0]).
  assert (P : trel (mrel Rv (S d)) (vecp (fun c : C => c) (S d) rhs) pE).
  { intros i Hi a b. unfold pE, vecp.
    rewrite (tuple_map_nth _ _ _ _ (PVar 0)), (tuple_map_nth _ _ _ _ (PVar 0)); auto.
    apply (make_poly_rel Rv R0 R1 Radd Rmul). intros c. unfold Rv. reflexivity. }
  split.
  - intros i Hi a b. unfold ball_rhs. rewrite (tuple_map_nth _ _ _ _ (0 : @mpoly C (S d))); auto.
    apply (mrel_map Rv); [exact Rb|]. apply P; auto.
  - intros i Hi. unfold ball_Fis, taylor_lists. rewrite (tuple_map_nth _ _ _ _ ([] : list (@mpoly C (S d)))); auto.
    destruct (seq_to_tuple _ _) as [t T]; cbn [proj1_sig]. rewrite (tuple_nth_indep _ _ _ 0), T; auto.
    apply (Forall2_mrel_map Rv (inbE w) (c_ball w) (S d)); [exact Rb|].
    apply (lie_taylor_list_rel Rv R0 R1 Radd Rmul d _ _ Nmax i P).
Qed.
End Enclosure.

Section Runs.
Context {C : Type} `{RawRingWithOpp (A := C)} {Ev Bt : Type} `{CB : CoeffBall C Bt} `{BA : BallApprox Ev Bt} `{BO : BallOps Bt}.
#[local] Existing Instance bt_setoid.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} {Nmax : nat} (D : ivp_data (E := Ev) ivp Nmax).

(* all steps ss at precision w with order N *)
Definition brun w N ss :=
  run w (ball_rhs w d ivp.(ivp_rhs)) (ball_Fis w d D.(Fis)) N ss (ball_y0 D w).

(* the truncation error bound of a step of size 2^-s, with weight exponent k and step
   radius r (ballstep.v) *)
Definition trunc N k r s : Q := qpow 2 k * (2 * qpow (r * Qmake 1 (Z.to_pos (Z.shiftl 1 s))) (S N)).

(* a step of size h = 2^-s that also keeps the rounding error (s + g <= w) and the
   truncation error below h 2^-g, and has h <= 2^-(g/4); it is the step of ballstep.v
   if it succeeds *)
Definition gstep w g N s (y : Bt^(S d)) : option (Bt^(S d)) :=
  let p := ball_rhs w d ivp.(ivp_rhs) in
  let k := weight_exp w y in
  if (Z.leb (g / 4) s && Z.leb (s + g) w && Qle_bool (trunc N k (radius w k p y) s) (Qmake 1 (Z.to_pos (Z.shiftl 1 (s + g)))))%bool
  then step w p (ball_Fis w d D.(Fis)) N s y else None.

Fixpoint grun w g N (ss : list Z) (y : Bt^(S d)) : option (Bt^(S d)) :=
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
  (y : Bt^(S d)) : Z * list Z :=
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

End Runs.
