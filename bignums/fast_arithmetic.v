(*
   Arithmetic with machine integers

   The types bigZ and bigQ of the Bignums library.  They use the 63-bit integers of Rocq,
   whose properties are axioms, so results computed with them depend on these axioms.

   Definitions:
     fast_arithmetic == the Arithmetic with bigZ and bigQ.  It is used in a file after

       #[local] Existing Instance fast_arithmetic.
*)
From Stdlib Require Import ZArith QArith Qround Lia.
From Stdlib Require Extraction ExtrOCamlInt63.
From Bignums Require Import BigZ BigQ.
Require Export intballs.

Definition bigQ_ceiling (q : bigQ) : Z :=
  match q with
  | BigQ.Qz z => BigZ.to_Z z
  | BigQ.Qq n d => BigZ.to_Z (BigZ.opp (BigZ.div (BigZ.opp n) (BigZ.Pos d)))
  end.

Lemma bigQ_ceiling_spec q : bigQ_ceiling q = Qceiling (BigQ.to_Q q).
Proof.
  destruct q as [z|n d]; cbn [bigQ_ceiling BigQ.to_Q].
  - unfold Qceiling, Qfloor, inject_Z. cbn. rewrite Z.div_1_r. ring.
  - rewrite BigZ.spec_opp, BigZ.spec_div, BigZ.spec_opp. change (BigZ.to_Z (BigZ.Pos d)) with (BigN.to_Z d).
    pose proof (BigN.spec_pos d) as P. rewrite BigN.spec_eqb, BigN.spec_0. destruct (Z.eqb_spec (BigN.to_Z d) 0) as [E|E].
    + rewrite E, Zdiv_0_r. reflexivity.
    + unfold Qceiling, Qfloor. cbn [Qopp Qnum Qden]. rewrite Z2Pos.id by lia. reflexivity.
Qed.

Definition fast_arithmetic : Arithmetic.
Proof.
  refine {| int_of_Z := BigZ.of_Z; Z_of_int := BigZ.to_Z; int_add := BigZ.add; int_sub := BigZ.sub; int_mul := BigZ.mul;
    int_opp := BigZ.opp; int_abs := BigZ.abs; int_shiftr := BigZ.shiftr;
    rat_of_Q := BigQ.of_Q; Q_of_rat := BigQ.to_Q; rat_mul := BigQ.mul; rat_ceiling := bigQ_ceiling |}.
  - exact BigZ.spec_of_Z.
  - exact BigZ.spec_add.
  - exact BigZ.spec_sub.
  - exact BigZ.spec_mul.
  - exact BigZ.spec_opp.
  - exact BigZ.spec_abs.
  - exact BigZ.spec_shiftr.
  - exact BigQ.spec_of_Q.
  - exact BigQ.spec_mul.
  - exact bigQ_ceiling_spec.
Defined.

(* extracted code computes with zarith instead (needs ExtrOcamlZBigInt) *)
Extract Constant fast_arithmetic => "let open Big_int_Z in {
  int_of_Z = Obj.magic; z_of_int = Obj.magic; int_add = Obj.magic add_big_int; int_sub = Obj.magic sub_big_int;
  int_mul = Obj.magic mult_big_int; int_opp = Obj.magic minus_big_int; int_abs = Obj.magic abs_big_int;
  int_shiftr = Obj.magic (fun x n -> shift_right_big_int x (int_of_big_int n)); rat_of_Q = Obj.magic; q_of_rat = Obj.magic;
  rat_mul = Obj.magic (fun a b -> { qnum = mult_big_int a.qnum b.qnum; qden = mult_big_int a.qden b.qden });
  rat_ceiling = Obj.magic (fun a -> minus_big_int (div_big_int (minus_big_int a.qnum) a.qden)) }".
