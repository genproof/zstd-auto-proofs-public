(* The buffer witness of the base a body computes with for a buffer that may be NULL (NullBuf.nbase): C3 computes
   with the caller's pointer itself, so the caller's buf_ok is that of the base.  An empty buffer passed as NULL
   needs no witness of its own (buf_ok holds at NULL: there is no array at NULL).
   Used by ZSTD_decompressStream's and ZSTD_decompressMultiFrame's proofs. *)
Require Import Zstd.proof.zstd.Spec_api6 Zstd.proof.zstd.NullBuf.
Local Open Scope logic.

Lemma buf_ok_base : forall gv W sh cap dst,
  buf_ok W sh cap dst -> buf_ok W sh cap (nbase gv dst).
Proof. intros gv W sh cap dst H. exact H. Qed.

(* an empty buffer at NULL: the array at NULL is impossible, so buf_ok holds with any witnesses *)
Lemma buf_ok_null : forall W sh n, buf_ok W sh n nullval.
Proof.
  intros W sh n. unfold buf_ok.
  assert_PROP (field_compatible (tarray tuchar n) [] nullval) as Hp by entailer!. destruct Hp; contradiction.
Qed.
