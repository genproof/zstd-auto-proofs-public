(* FS3 streaming, case zdss_load: the caller's buffers in the loop invariant are S3Main.mbuf (an array, or nothing at
   a NULL base when empty) and the pointers into them S3Main.optr (NULL at a NULL base).  The case reads the input:
   when it holds bytes it is an array and the pointers are offsets (ld_ptrs); an empty input may be NULL, and then
   every pointer into it is NULL (ld_nulls). *)
Require Import Zstd.proof.dec.v3.FS.stream.load.L3Stmts.
Local Open Scope logic.

Lemma ld_mbuf_ne sh n c p : p <> nullval -> mbuf sh n c p = data_at sh (tarray tuchar n) c p.
Proof. intros Hp. unfold mbuf. rewrite if_false by exact Hp. reflexivity. Qed.

(* a buffer with bytes is not at NULL *)
Lemma ld_mbuf_pos_ne sh n c p : 0 < n -> mbuf sh n c p |-- !! (p <> nullval).
Proof.
intros Hn. unfold mbuf. destruct (eq_dec p nullval) as [E | E].
- entailer!.
- apply prop_right. exact E.
Qed.

(* an empty buffer at NULL has no cells *)
Lemma ld_mbuf_null_len sh n c p : p = nullval -> mbuf sh n c p |-- !! (n = 0 /\ c = []).
Proof. intros ->. unfold mbuf. rewrite if_true by reflexivity. entailer!. Qed.

Lemma ld_optr_null k p : p = nullval -> optr k p = nullval.
Proof. intros ->. apply optr_null. Qed.

(* every optr / mbuf at a base known not to be NULL, in array form *)
Ltac ld_ne := match goal with H: _ <> nullval |- _ <> nullval => exact H end.
Ltac ld_ptrs :=
  repeat match goal with
  | |- context [optr ?k ?p] => rewrite (optr_ptr k p) by ld_ne
  | |- context [mbuf ?sh ?n ?c ?p] => rewrite (ld_mbuf_ne sh n c p) by ld_ne
  end.

(* every optr at a base known to be NULL, as NULL *)
Ltac ld_nulls :=
  repeat match goal with
  | |- context [optr ?k ?p] =>
      rewrite (ld_optr_null k p) by (match goal with H: _ = nullval |- _ = nullval => exact H end)
  end.

(* a test that VST has refuted: the hypothesis x <> x *)
Ltac ld_neq_self := exfalso; match goal with H: ?x <> ?y |- _ => apply H; reflexivity end.
