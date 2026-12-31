(*
   Printing computed solutions

   Definitions:
     interval n a b == the interval from a to b, rounded outwards to n decimal digits
     digits n x == an interval with n digits for a computed real number x
     decimal q == the same number as a decimal fraction, if its denominator is a power of two
     table D T Nmax k wmax m == the times and intervals for the solution after every m-th step
         of solve, and at the end; a complex number gives two intervals, for the real and
         the imaginary part
     solution D T Nmax k wmax == all points computed by solve, as the list of lists of integers that
         is drawn by plot (plot/plotting.v)
     read_points l == the times and intervals that are encoded in this list
     within x I == the real number x lies in the interval I

   Main results:
     digits_correct : x lies in the interval digits n x, whose radius is at most 10^-n
     digits_within : x lies in every interval that contains digits n x
     table_correct : there is a solution of the problem, and at the time of every row its
         components lie in the intervals of that row
     solution_correct : the same for the points of solution
*)
From Stdlib Require Import ZArith QArith Qround Qabs Qpower List Lia Lqa.
From Stdlib Require Import Setoid Classes.SetoidClass.
From Stdlib Require Import Reals.Abstract.ConstructiveReals.
Require Import tuple algebra archimedean polyivp normedspace complex derivative odesolution polyode ball ballreals complexball.
Require Import coefficients transfer ballstep ballsolver real_solver complex_solver correctness streaming.
Import ListNotations.

Definition interval (n : nat) (a b : Q) : Q * Q :=
  let p := (10 ^ Pos.of_nat n)%positive in (Qfloor (a * (Zpos p # 1)) # p, Qceiling (b * (Zpos p # 1)) # p).

Definition digits (n : nat) (x : BReal) : Q * Q :=
  let k := (4 * N.of_nat n + 3)%N in let b := bs x k in
  interval n (ball_center k b - ball_radius k b) (ball_center k b + ball_radius k b).

Definition decimal (q : Q) : Q :=
  let k := Z.log2 (Zpos (Qden q)) in
  if (Zpos (Qden q) =? 2 ^ k)%Z then (Qnum q * 5 ^ k) # Z.to_pos (10 ^ k) else q.

#[global] Instance complex_ball_type : BallType GQ cball | 10 := {}.

Definition table {C Bt E : Type} `{PB : BallType C Bt} `{RawRingWithOpp (A := C)} `{CB : !CoeffBall C Bt}
  `{BA : !BallApprox E Bt} `{BO : !BallOps Bt} `{BP : !BallParts Bt} {d} {ivp : APIVP (C := C) (d := S d)}
  (D : ivp_data (E := E) ivp) (T : Q) (Nmax k : nat) (wmax : Z) (m : nat) : list (Q * list (Q * Q)) :=
  let '(w, l) := solve (Bt := Bt) D T Nmax k wmax in
  map (fun n => let l' := firstn (n * m) l in
    (decimal (time (map fst l')),
     map (fun '(c, r) => interval 6 ((c # Z.to_pos (Z.shiftl 1 w)) - (r # Z.to_pos (Z.shiftl 1 w)))
                                    ((c # Z.to_pos (Z.shiftl 1 w)) + (r # Z.to_pos (Z.shiftl 1 w))))
       (flat_map ball_parts (proj1_sig (last_ball (ball_y0 D w) l')))))
    (seq 0 (S ((length l + m - 1) / m))).

(* the points of a run l from the ball y at time t, with their times *)
Fixpoint run_points {A : Type} (t : Q) (y : A) (l : list (Z * A)) : list (Q * A) :=
  (t, y) :: match l with [] => [] | (s, y') :: l' =>
    run_points (Qred (t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))) y' l' end.

(* First row: the precision w and the number of real parts of a component.  Then for each point the
   numerator and the denominator of the time, and for each real part of each component the midpoint
   and the radius, in units 2^-w. *)
Definition solution {C Bt E : Type} `{PB : BallType C Bt} `{RawRingWithOpp (A := C)} `{CB : !CoeffBall C Bt}
  `{BA : !BallApprox E Bt} `{BO : !BallOps Bt} `{BP : !BallParts Bt} {d} {ivp : APIVP (C := C) (d := S d)}
  (D : ivp_data (E := E) ivp) (T : Q) (Nmax k : nat) (wmax : Z) : list (list Z) :=
  let '(w, l) := solve (Bt := Bt) D T Nmax k wmax in
  [w; Z.of_nat parts] ::
  map (fun '(t, y) => Qnum t :: Zpos (Qden t) ::
         flat_map (fun '(c, r) => [c; r]) (flat_map ball_parts (proj1_sig y)))
    (run_points 0 (ball_y0 D w) l).

Fixpoint read_intervals (w : Z) (row : list Z) : list (Q * Q) :=
  match row with
  | c :: r :: row' => let p := Z.to_pos (Z.shiftl 1 w) in ((c # p) - (r # p), (c # p) + (r # p)) :: read_intervals w row'
  | _ => [] end.

Definition read_points (l : list (list Z)) : list (Q * list (Q * Q)) :=
  match l with
  | (w :: _) :: rows => map (fun row => (nth 0 row 0%Z # Z.to_pos (nth 1 row 1%Z), read_intervals w (skipn 2 row))) rows
  | _ => [] end.

(** * Rounding *)
Lemma interval_below n a b : QArith_base.Qle (fst (interval n a b)) a.
Proof.
  unfold interval. cbn [fst]. set (p := (10 ^ Pos.of_nat n)%positive). pose proof (Qfloor_le (a * (Zpos p # 1))) as F.
  set (f := Qfloor _) in *. unfold QArith_base.Qle, inject_Z, QArith_base.Qmult in *. cbn [Qnum Qden] in *. lia.
Qed.

Lemma interval_above n a b : QArith_base.Qle b (snd (interval n a b)).
Proof.
  unfold interval. cbn [snd]. set (p := (10 ^ Pos.of_nat n)%positive). pose proof (Qle_ceiling (b * (Zpos p # 1))) as F.
  set (f := Qceiling _) in *. unfold QArith_base.Qle, inject_Z, QArith_base.Qmult in *. cbn [Qnum Qden] in *. lia.
Qed.

(** * Times *)
Lemma decimal_eq q : Qeq (decimal q) q.
Proof.
  unfold decimal. set (k := Z.log2 _). destruct (Z.eqb_spec (Zpos (Qden q)) (2 ^ k)) as [E|]; [|reflexivity].
  assert (K : (0 <= k)%Z) by apply Z.log2_nonneg. unfold Qeq. cbn [Qnum Qden].
  rewrite Z2Pos.id by (apply Z.pow_pos_nonneg; lia). rewrite E. change 10%Z with (5 * 2)%Z. rewrite Z.pow_mul_l. ring.
Qed.

Lemma fold_time l : forall p q, Qeq p q -> Qeq (fold_left (fun t s => t + (1 # Z.to_pos (Z.shiftl 1 s)))%Q l p)
  (fold_left (fun t s => t + (1 # Z.to_pos (Z.shiftl 1 s)))%Q l q).
Proof. induction l as [|a l IH]; intros p q Eq; [exact Eq|]. apply IH. rewrite Eq. reflexivity. Qed.

Lemma time_firstn i ss : QArith_base.Qle 0 (time (firstn i ss)) /\ QArith_base.Qle (time (firstn i ss)) (time ss).
Proof.
  assert (G : forall l q, QArith_base.Qle q (fold_left (fun t s => (t + (1 # Z.to_pos (Z.shiftl 1 s)))%Q) l q)).
  { induction l as [|a l IH]; intros q; cbn [fold_left]; [apply Qle_refl|]. refine (Qle_trans _ _ _ _ (IH _)).
    assert (QArith_base.Qle 0 (1 # Z.to_pos (Z.shiftl 1 a))) by discriminate. lra. }
  unfold time. rewrite !Qred_correct. split; [apply G|].
  rewrite <- (firstn_skipn i ss) at 2. rewrite fold_left_app. apply G.
Qed.

Section Within.
Context `{CR : ConstructiveReals}.
Local Abbreviation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.
Add Ring RRing : (ComRingTheory (A := R)).

Definition within (x : R) (I : Q * Q) : Prop := inject_Q (fst I) <= x /\ x <= inject_Q (snd I).

Lemma near_bounds (x : R) c r : near x c r -> within x (c - r, c + r)%Q.
Proof.
  unfold near. intros N. split; cbn [fst snd].
  - rewrite inject_Q_minus.
    assert (L : inject_Q c - x <= inject_Q r).
    { apply (le_trans _ _ _ (le_abs _)). rewrite abs_minus_sym. exact N. }
    apply (le_plus_compat _ _ (x - inject_Q r)) in L.
    assert (E1 : (inject_Q c - x + (x - inject_Q r)) == (inject_Q c - inject_Q r)) by ring. rewrite E1 in L.
    assert (E2 : (inject_Q r + (x - inject_Q r)) == x) by ring. rewrite E2 in L. exact L.
  - rewrite archimedean.Qplus. pose proof (le_plus_compat _ _ (inject_Q c) (le_trans _ _ _ (le_abs _) N)) as L.
    assert (E3 : (x - inject_Q c + inject_Q c) == x) by ring. rewrite E3 in L. rewrite addC. exact L.
Qed.

Lemma near_within n (x : R) c r : near x c r -> within x (interval n (c - r) (c + r)).
Proof.
  intros N. destruct (near_bounds x c r N) as [A B]. split.
  - refine (le_trans _ _ _ _ A). apply archimedean.Qle, interval_below.
  - refine (le_trans _ _ _ B _). apply archimedean.Qle, interval_above.
Qed.
End Within.

Lemma digits_radius n (x : BR) a b : digits n x = (a, b) -> QArith_base.Qle ((b - a) / 2) (Qpower 10 (- Z.of_nat n)).
Proof.
  unfold digits, interval. set (k := (4 * N.of_nat n + 3)%N). pose proof (bs_e x k) as He.
  destruct (bs x k) as [c r]. cbn [e] in He. unfold ball_center, ball_radius. cbn [m e].
  set (p := (10 ^ Pos.of_nat n)%positive). set (u := (_ * (Zpos p # 1))%Q). set (v := (((c # pw k) + (r # pw k)) * _)%Q).
  intros E. pose proof (f_equal fst E) as Ea. pose proof (f_equal snd E) as Eb. cbn [fst snd] in Ea, Eb. subst a b. clear E.
  assert (K : Zpos (pw k) = (8 * 16 ^ Z.of_nat n)%Z).
  { rewrite pw_spec. subst k. change 16%Z with (2 ^ 4)%Z. rewrite <- Z.pow_mul_r by lia.
    change 8%Z with (2 ^ 3)%Z. rewrite <- Z.pow_add_r by lia. f_equal; lia. }
  assert (P16 : (0 < 16 ^ Z.of_nat n)%Z) by (apply Z.pow_pos_nonneg; lia).
  (* the rounded ends are less than 2 further apart than u and v *)
  assert (W : ((Qceiling v - Qfloor u - 2) * 16 ^ Z.of_nat n < Zpos p)%Z).
  { pose proof (Qlt_floor u) as F. pose proof (Qceiling_lt v) as G. set (f := Qfloor u) in *. set (g := Qceiling v) in *.
    assert (D : Qeq (v - u) (2 * r * Zpos p # pw k)).
    { unfold u, v, Qeq, Qminus, QArith_base.Qplus, QArith_base.Qmult, Qopp. cbn [Qnum Qden]. rewrite ?Pos2Z.inj_mul. ring. }
    assert (L : QArith_base.Qlt (inject_Z (g - f - 2)) (2 * r * Zpos p # pw k)).
    { rewrite <- D. unfold Z.sub in *. rewrite ?inject_Z_plus, ?inject_Z_opp in *. change (inject_Z 1) with 1%Q in *. change (inject_Z 2) with 2%Q.
      change (inject_Z (-1)) with (-1)%Q in *. lra. }
    unfold QArith_base.Qlt, inject_Z in L. cbn [Qnum Qden] in L. rewrite K in L. nia. }
  rewrite Qpower_opp. change (10 : Q) with (inject_Z 10). rewrite <- Zpower_Qpower by lia.
  set (g := Qceiling v) in *. set (f := Qfloor u) in *.
  assert (Q10 : (0 < 10 ^ Z.of_nat n)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (B : ((g - f) * 10 ^ Z.of_nat n <= 2 * Zpos p)%Z).
  { destruct n as [|n]; [cbn in *; lia|].
    assert (Ep : Zpos p = (10 ^ Z.of_nat (S n))%Z) by (unfold p; rewrite Pos2Z.inj_pow; f_equal; lia).
    assert (T : (10 ^ Z.of_nat (S n) <= 16 ^ Z.of_nat (S n))%Z) by (apply Z.pow_le_mono_l; lia).
    rewrite <- Ep in *. assert (g - f - 2 < 1)%Z by (apply (Z.mul_lt_mono_pos_r _ _ _ P16); lia). apply Z.mul_le_mono_nonneg_r; lia. }
  apply Qle_shift_div_r; [reflexivity|].
  destruct (10 ^ Z.of_nat n)%Z as [|q|q]; try lia. unfold QArith_base.Qle, Qminus, QArith_base.Qplus, QArith_base.Qmult, Qopp, Qinv, inject_Z.
  cbn [Qnum Qden]. rewrite ?Pos2Z.inj_mul. nia.
Qed.

Theorem digits_correct n (x : BR) I : digits n x = I ->
  within x I /\ QArith_base.Qle ((snd I - fst I) / 2) (Qpower 10 (- Z.of_nat n)).
Proof.
  intros <-. split; [|apply (digits_radius n x), surjective_pairing].
  unfold digits. apply near_within. exact (proj2 (proj2 (inb_toC _ x _) (contains_toC x (4 * N.of_nat n + 3)%N))).
Qed.

(* so x lies in every interval that contains digits n x, which can be checked by computation *)
Theorem digits_within n (x : BR) a b : (a <= fst (digits n x))%Q -> (snd (digits n x) <= b)%Q -> within x (a, b).
Proof.
  intros A B. destruct (digits_correct n x _ eq_refl) as [[L U] _]. split; cbn [fst snd].
  - refine (le_trans _ _ _ _ L). apply archimedean.Qle, A.
  - refine (le_trans _ _ _ U _). apply archimedean.Qle, B.
Qed.

(** * The table *)
Section Lists.
Lemma Forall2_nth {X Y : Type} (P : X -> Y -> Prop) l1 : forall l2, length l1 = length l2 ->
  (forall i, (i < length l1)%nat -> forall a b, P (nth i l1 a) (nth i l2 b)) -> Forall2 P l1 l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] L H; try discriminate; constructor.
  - exact (H 0%nat ltac:(cbn; lia) x y).
  - apply IH; [injection L; auto|]. intros i Hi. apply (H (S i)). cbn. lia.
Qed.

Lemma Forall2_flat_map {X Y X' Y'} (P : X -> Y -> Prop) (Q : X' -> Y' -> Prop) f g l1 l2 :
  (forall x y, P x y -> Forall2 Q (f x) (g y)) -> Forall2 P l1 l2 -> Forall2 Q (flat_map f l1) (flat_map g l2).
Proof. intros H. induction 1; cbn; [constructor|apply Forall2_app; auto]. Qed.

Lemma Forall2_map_r {X Y Z} (P : X -> Y -> Prop) (Q : X -> Z -> Prop) (g : Y -> Z) l1 l2 :
  (forall x y, P x y -> Q x (g y)) -> Forall2 P l1 l2 -> Forall2 Q l1 (map g l2).
Proof. intros H. induction 1; cbn; constructor; auto. Qed.

(* the points of a run are those after the first i steps *)
Lemma run_points_in {A} (l : list (Z * A)) : forall q a t b, Qred q = q -> In (t, b) (run_points q a l) ->
  exists i, (i <= length l)%nat /\ b = last (map snd (firstn i l)) a /\
    t = Qred (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q (map fst (firstn i l)) q).
Proof.
  induction l as [|[s a'] l IH]; intros q a t b Eq [I|I]; try (injection I as <- <-; exists 0%nat; cbn; auto with arith); [destruct I|].
  destruct (IH _ _ _ _ (Qred_complete _ _ (Qred_correct _)) I) as [i [Hi [-> ->]]]. exists (S i). split; [cbn; lia|]. split.
  - cbn [firstn map snd]. generalize (map snd (firstn i l)). clear. intros l. revert a a'.
    induction l as [|x l IH]; intros a a'; [reflexivity|]. cbn [last]. destruct l; [reflexivity|]. exact (IH a a').
  - cbn [firstn map fst fold_left]. apply Qred_complete, fold_time, Qred_correct.
Qed.

Lemma run_points_last {A} (l : list (Z * A)) : forall q a x, Qred q = q ->
  fst (last (run_points q a l) x) = Qred (fold_left (fun t s => t + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))%Q (map fst l) q).
Proof.
  induction l as [|[s a'] l IH]; intros q a x Eq; [symmetry; exact Eq|].
  transitivity (fst (last (run_points (Qred (q + Qmake 1 (Z.to_pos (Z.shiftl 1 s)))) a' l) x)); [destruct l as [|[]]; reflexivity|].
  rewrite IH by apply Qred_complete, Qred_correct. cbn [map fst fold_left]. apply Qred_complete, fold_time, Qred_correct.
Qed.

Lemma length_run_points {A} (l : list (Z * A)) : forall q a, length (run_points q a l) = S (length l).
Proof. induction l as [|[s a'] l IH]; intros q a; [reflexivity|]. cbn [run_points length]. rewrite IH. reflexivity. Qed.

Lemma read_intervals_row w (l : list (Z * Z)) : read_intervals w (flat_map (fun '(c, r) => [c; r]) l) =
  map (fun '(c, r) => let p := Z.to_pos (Z.shiftl 1 w) in ((c # p) - (r # p), (c # p) + (r # p))) l.
Proof. induction l as [|[c r] l IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
End Lists.

Section Table.
Context `{CR : ConstructiveReals}.
Local Abbreviation R := (CRcarrier CR).
#[local] Existing Instances CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps CR_semiRing CR_ring | 0.
Local Open Scope algebra_scope.

#[local] Obligation Tactic := idtac.

(* the real numbers enclosed by the parts of a ball *)
Class PartsSound (E Bt : Type) `{NormedAlgebra (CR := CR) E} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
    `{BP : !BallParts Bt} := {
  real_parts : E -> list R;
  real_parts_in w x b : inbE w x b -> Forall2 (fun v '(c, r) => near v (c # Z.to_pos (Z.shiftl 1 w)) (r # Z.to_pos (Z.shiftl 1 w))) (real_parts x) (ball_parts b) }.

#[global] Program Instance real_parts_sound : PartsSound R ball := {| real_parts x := [x] |}.
Next Obligation. intros w x b [_ N]. repeat constructor. exact N. Qed.

#[global] Program Instance complex_parts_sound : PartsSound (@cx CR) cball := {| real_parts x := [re x; im x] |}.
Next Obligation.
  intros w x b [_ N].
  change (abs (re x - inject_Q (cr b # Z.to_pos (Z.shiftl 1 w))) + abs (im x - inject_Q (ci b # Z.to_pos (Z.shiftl 1 w)))
    <= inject_Q (ce b # Z.to_pos (Z.shiftl 1 w))) in N.
  repeat constructor; unfold near; refine (le_trans _ _ _ _ N); [|rewrite addC]; apply le_plus_nonneg_r, abs_nonneg.
Qed.

Context {E : Type} `{NormedAlgebra (CR := CR) E} `{!BanachSpace (CR := CR) E}.
Context {Bt : Type} `{BO : BallOps Bt} `{BS : !BallSound (CR := CR) (E := E) (Bt := Bt)}
  `{BA : !BallApprox E Bt} `{AS : !ApproxSound (CR := CR) (E := E) (Bt := Bt)} `{BP : !BallParts Bt} `{PS : !PartsSound E Bt}.
Context {C : Type} `{PB : BallType C Bt} `{C_opp : RawRingWithOpp (A := C)} `{CV : !CoeffVal C E} `{CB : !CoeffBall C Bt}
  `{CS : !CoeffsSound (CR := CR) (E := E) (Bt := Bt) (C := C)}.
Context {d : nat} {ivp : APIVP (C := C) (d := S d)} (D : ivp_data (E := E) ivp).

Lemma parts_near w (u : E^(S d)) (b : Bt^(S d)) : u ∈[w] b ->
  Forall2 (fun v '(c, r) => near v (c # Z.to_pos (Z.shiftl 1 w)) (r # Z.to_pos (Z.shiftl 1 w)))
    (flat_map real_parts (proj1_sig u)) (flat_map ball_parts (proj1_sig b)).
Proof.
  intros B. apply (Forall2_flat_map (inbE w)); [apply real_parts_in|]. unfold trel, tuple_nth in B.
  destruct u as [u Lu], b as [v Lv]. cbn [proj1_sig]. apply Forall2_nth; [congruence|]. rewrite Lu. exact B.
Qed.

Theorem table_correct T Nmax k wmax m : let rows := table (Bt := Bt) D T Nmax k wmax m in (1 < length rows)%nat ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (fst (last rows (0%Q, [])))) y *
    (forall t row, In (t, row) rows -> Forall2 within (flat_map real_parts (proj1_sig (y (inject_Q t)))) row) }.
Proof.
  cbv zeta. unfold table. pose proof (solve_correct (Bt := Bt) D T Nmax k wmax) as Hs.
  destruct solve as [w l]. rewrite length_map, length_seq. intros L.
  assert (M : (0 < m)%nat) by (destruct m; [cbn in L; lia|lia]).
  assert (L0 : (0 < length l)%nat).
  { destruct (length l) as [|n]; [|lia]. rewrite Nat.div_small in L; lia. }
  destruct (Hs L0) as [y [Sy By]]. exists y. split.
  - rewrite seq_S, map_app. cbn [map]. rewrite last_last. cbn [fst]. rewrite firstn_all2.
    { apply (ivp_solution_change _ _ _ _ _ _ _ _ (fun _ => reflexivity _) (reflexivity _)) with (2 := Sy).
      apply archimedean.Qle. rewrite decimal_eq. apply Qle_refl. }
    pose proof (Nat.div_mod_eq (length l + m - 1) m). pose proof (Nat.mod_upper_bound (length l + m - 1) m). cbn [Nat.add]. nia.
  - intros t row I. apply in_map_iff in I. destruct I as [n [En _]]. injection En as <- <-.
    apply (Forall2_map_r (fun v '(c, r) => near v (c # Z.to_pos (Z.shiftl 1 w)) (r # Z.to_pos (Z.shiftl 1 w)))).
    { intros v [c r]. apply near_within. }
    apply parts_near.
    set (i := Nat.min (n * m) (length l)).
    assert (Ei : firstn (n * m) l = firstn i l).
    { unfold i. destruct (Nat.min_spec (n * m) (length l)) as [[_ ->]|[Hl ->]]; [reflexivity|].
      rewrite firstn_all. apply firstn_all2, Hl. }
    rewrite Ei. pose proof (By i (Nat.le_min_r _ _)) as Bi.
    assert (Ey : y (inject_Q (decimal (time (map fst (firstn i l))))) == y (inject_Q (time (map fst (firstn i l))))).
    { rewrite <- firstn_map. destruct (time_firstn i (map fst l)) as [T0 T1].
      apply (deriv_proper _ _ _ _ (snd Sy)); try (split; apply archimedean.Qle; rewrite ?decimal_eq; assumption).
      apply injectQ_proper, decimal_eq. }
    intros j J a b. refine (inbE_proper w _ _ _ _ (Bi j J a b)). apply tuple_nth_proper; [symmetry; exact Ey|reflexivity].
Qed.

Theorem solution_correct T Nmax k wmax : let rows := read_points (solution (Bt := Bt) D T Nmax k wmax) in (1 < length rows)%nat ->
  { y : R -> E^(S d) &
    ivp_solution (poly_field (pE (E := E) d ivp.(ivp_rhs))) (inject_Q 0) (start D) (inject_Q (fst (last rows (0%Q, [])))) y *
    (forall t row, In (t, row) rows -> Forall2 within (flat_map real_parts (proj1_sig (y (inject_Q t)))) row) }.
Proof.
  cbv zeta. unfold solution. pose proof (solve_correct (Bt := Bt) D T Nmax k wmax) as Hs.
  destruct solve as [w l]. cbn [read_points]. rewrite map_map.
  rewrite (map_ext _ (fun p => (fst p, map (fun '(c, r) => let p := Z.to_pos (Z.shiftl 1 w) in ((c # p) - (r # p), (c # p) + (r # p)))
    (flat_map ball_parts (proj1_sig (snd p)))))).
  2: { intros [[n q] b]. cbn [nth skipn Qnum Qden Z.to_pos fst snd]. f_equal. apply read_intervals_row. }
  rewrite length_map, length_run_points. intros L. destruct (Hs (proj2 (Nat.succ_lt_mono _ _) L)) as [y [Sy By]]. exists y. split.
  - assert (F : forall X Y Z (g : X * Y -> Z) (m : list (X * Y)) x z, m <> [] -> fst (last (map (fun p => (fst p, g p)) m) z) = fst (last m x)).
    { intros X Y Z g m x z. induction m as [|p [|p' m] IH]; intros N; [contradiction|reflexivity|]. apply IH. discriminate. }
    rewrite (F _ _ _ _ _ (0%Q, ball_y0 (Bt := Bt) D w)) by (destruct l as [|[]]; discriminate).
    rewrite run_points_last by reflexivity. exact Sy.
  - intros t row I. apply in_map_iff in I. destruct I as [[q b] [En I]]. injection En as <- <-.
    destruct (run_points_in _ _ _ _ _ eq_refl I) as [i [Hi [-> ->]]].
    apply (Forall2_map_r (fun v '(c, r) => near v (c # Z.to_pos (Z.shiftl 1 w)) (r # Z.to_pos (Z.shiftl 1 w)))).
    { intros v [c r]. apply near_bounds. }
    apply parts_near. exact (By i Hi).
Qed.
End Table.

(* archimedean.v makes these opaque for the proofs; compute needs them to evaluate initial values *)
Global Transparent CR_setoid CR_rawRing CR_rawRingWithOpp CR_rawFieldOps.
