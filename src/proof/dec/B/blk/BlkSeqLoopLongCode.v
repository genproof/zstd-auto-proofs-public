(* The body of ZSTD_decompressSequencesLong cut in pieces, one per part of its proof: the prologue (lg_pro) and the
   setup of the sequence state (lg_init), both with a hole REST for the rest of the body; the prefetch loop's body
   (lg_adv_body); the main loop's decoding (lg_main_dec), its overlap check (lg_main_chk) and its two branches
   (lg_main_x1, lg_main_x2); the end-of-stream check (lg_end); the final loop's lookup (lg_fin_pre), check
   (lg_fin_chk) and branches (lg_fin_x1, lg_fin_x2); the saving of the repcodes (lg_reps); the last literals and the
   result (lg_epi).  Each piece is extracted from the Clight body of src/zstd/code.v by computation (only the
   accessors below and the function's record are unfolded, so the pieces keep the names of the identifiers);
   lg_body_eq: the body is the composition of the pieces. *)
From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Require Import Zstd.zstd.code.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

(* The sub-statement at a path: 0/1 are the two parts of a sequence, the two branches of an if, the two statements
   of a loop. *)
Definition lg_child (i: nat) (s: statement) : statement :=
  match s, i with
  | Ssequence a _, O | Sifthenelse _ a _, O | Sloop a _, O => a
  | Ssequence _ b, S _ | Sifthenelse _ _ b, S _ | Sloop _ b, S _ => b
  | _, _ => Sskip
  end.

Fixpoint lg_at (p: list nat) (s: statement) : statement :=
  match p with nil => s | i :: p' => lg_at p' (lg_child i s) end.

(* The n-th tail of a right-nested sequence, and the sequence with that tail replaced by REST. *)
Fixpoint lg_tail (n: nat) (s: statement) : statement :=
  match n with O => s | S n' => match s with Ssequence _ b => lg_tail n' b | _ => Sskip end end.

Fixpoint lg_head (n: nat) (s: statement) (REST: statement) : statement :=
  match n with O => REST | S n' => match s with Ssequence a b => Ssequence a (lg_head n' b REST) | _ => s end end.

(* the body after the prologue: `if (nbSeq) { setup; loops; repcodes }` followed by the epilogue *)
Definition lg_after_pro : statement := lg_tail 8%nat (fn_body f_ZSTD_decompressSequencesLong_body).
(* the then-branch of `if (nbSeq)` *)
Definition lg_then : statement := lg_at (0 :: 0 :: nil)%nat lg_after_pro.
(* the loops and the repcodes, after the setup of the sequence state *)
Definition lg_loops : statement := lg_tail 8%nat lg_then.

Definition lg_epi : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_after_pro fn_body f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: nil)%nat lg_after_pro.

Definition lg_reps : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 1 :: 1 :: 1 :: 1 :: nil)%nat lg_loops.

Definition lg_fin_x2 : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 1 :: 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: 1 :: 1 :: nil)%nat lg_loops.

Definition lg_fin_x1 : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 1 :: 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_fin_chk : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 1 :: 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_fin_pre : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 1 :: 1 :: 1 :: 0 :: 0 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_end : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_main_x2 : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 0 :: 0 :: 1 :: 1 :: 1 :: 1 :: nil)%nat lg_loops.

Definition lg_main_x1 : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_main_chk : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 0 :: 0 :: 1 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_main_dec : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (1 :: 0 :: 0 :: 1 :: 0 :: nil)%nat lg_loops.

Definition lg_adv_body : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_tail lg_loops lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_at (0 :: 1 :: 0 :: 1 :: nil)%nat lg_loops.

Definition lg_init (REST: statement) : statement :=
  Eval cbv beta iota delta [lg_at lg_child lg_head lg_tail lg_then lg_after_pro fn_body
    f_ZSTD_decompressSequencesLong_body] in
  lg_head 8%nat lg_then REST.

Definition lg_pro (REST: statement) : statement :=
  Eval cbv beta iota delta [lg_head fn_body f_ZSTD_decompressSequencesLong_body] in
  lg_head 8%nat (fn_body f_ZSTD_decompressSequencesLong_body) REST.

Lemma lg_body_eq : fn_body f_ZSTD_decompressSequencesLong_body =
  (lg_pro (Ssequence (Sifthenelse (Etempvar _nbSeq tint) (lg_init (Ssequence (Ssequence (Sset _seqNb (Econst_int (Int.repr 0) tint)) (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar _seqNb tint) (Etempvar _seqAdvance tint) tint) Sskip Sbreak) lg_adv_body) (Sset _seqNb (Ebinop Oadd (Etempvar _seqNb tint) (Econst_int (Int.repr 1) tint) tint)))) (Ssequence (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar _seqNb tint) (Etempvar _nbSeq tint) tint) Sskip Sbreak) (Ssequence lg_main_dec (Ssequence lg_main_chk (Sifthenelse (Etempvar _t'17 tint) lg_main_x1 lg_main_x2)))) (Sset _seqNb (Ebinop Oadd (Etempvar _seqNb tint) (Econst_int (Int.repr 1) tint) tint))) (Ssequence lg_end (Ssequence (Sset _seqNb (Ebinop Osub (Etempvar _seqNb tint) (Etempvar _seqAdvance tint) tint)) (Ssequence (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar _seqNb tint) (Etempvar _nbSeq tint) tint) Sskip Sbreak) (Ssequence lg_fin_pre (Ssequence lg_fin_chk (Sifthenelse (Etempvar _t'27 tint) lg_fin_x1 lg_fin_x2)))) (Sset _seqNb (Ebinop Oadd (Etempvar _seqNb tint) (Econst_int (Int.repr 1) tint) tint))) lg_reps)))))) Sskip) lg_epi)).
Proof. reflexivity. Qed.
