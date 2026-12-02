(* FS3 streaming: the epilogue's head, piece: output->pos = GP_DIFF(op, output->dst).  The code re-reads op
   and output->dst and tests their equality before it subtracts (GP_DIFF: NULL - NULL is undefined in
   CompCert); the buffer may be NULL when it is empty (C3): then op and output->dst are both NULL and the equal
   arm gives 0; two different pointers are in one caller's buffer, and the difference is op's offset.  The temps
   src and dst are dropped after this piece. *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.epi.E3Defs Zstd.proof.dec.v3.FS.stream.epi.E3Vst Zstd.proof.dec.v3.FS.stream.epi.E3T0 Zstd.proof.dec.v3.FS.stream.epi.E3H0.
Local Open Scope logic.

Section CM_E3HOut_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


(* epi_sub_pp0 for any buffer offset up to PTRDIFF_MAX: op - ostart of a caller's buffer of any size *)
Lemma epi_sub_pp0_any_out : forall p i, isptr p -> 0 <= i <= 2 ^ 63 - 1 ->
  force_val (sem_sub_pp tschar (offset_val i p) p) = Vlong (Int64.repr i).
Proof.
intros p i Hp Hi. destruct p; try contradiction.
unfold sem_sub_pp; simpl. rewrite if_true by auto. simpl. f_equal.
rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l. rewrite Ptrofs.divs_one by reflexivity.
unfold Vptrofs. unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma head_out : forall (Espec: OracleKind) DENT TABS (a: dsa) (k: cst3) (ipc opc: Z) (oc1: list val),
  dsa_ok a -> a_opos a <= opc <= a_osz a ->
  semax epi_Delta0 (hpre DENT TABS a k ipc ipc (a_opos a) opc oc1 [temp _src (a_ib a); temp _dst (a_ob a)]) ds_h2
    (normal_ret_assert (hpre DENT TABS a k ipc ipc opc opc oc1 [])).
Proof.
intros Espec DENT TABS a k ipc opc oc1 Ha Hop.
pose proof Ha as (Hbufo & Hbufi & Hstbuf & Hwso & Hwsi & Hwsob & Hrsb & Hdict & Herr & Hopos & Hosz & Hloc0 &
                  Hipos & Hisz & Hlibs & Hbibs & Hstout0 & Hw0 & Hstpos & _).
epi_fstart. unfold ds_h2.
assert_PROP ((a_ob a = nullval /\ a_osz a = 0 /\ oc1 = []) \/ isptr (a_ob a)) as Pob
  by (sep_apply (mbuf_cases (a_shob a) (a_osz a) oc1 (a_ob a)); entailer!).
assert (Pob0: a_ob a = nullval \/ isptr (a_ob a)) by tauto.
change (a_obf a) with (a_ob a).
forward.
{ (* op's value is NULL or a pointer *)
  entailer!. destruct Pob0 as [E|P]; [rewrite E, optr_null; reflexivity |
    rewrite optr_ptr by (intros E; rewrite E in P; contradiction); destruct (a_ob a); try contradiction; exact I]. }
forward.
match goal with |- semax _ (PROPx _ (LOCALx (_ :: ?L) (SEPx ?S))) _ _ =>
  forward_if (PROPx [] (LOCALx (temp _t'73 (Vlong (Int64.repr opc)) :: L) (SEPx S))) end.
{ (* op == output->dst: two NULLs, or two pointers into the caller's buffer *)
  replace (denote_tc_test_eq (optr opc (a_ob a)) (a_ob a))
    with (denote_tc_test_eq (optr opc (a_ob a)) (optr 0 (a_ob a))) by (rewrite optr_zero; auto).
  apply epi_tc_test_eq_o; auto.
  - epi_wvp_o (a_W a) (a_shob a) oc1 (a_ob a).
  - epi_wvp_o (a_W a) (a_shob a) oc1 (a_ob a). }
{ (* equal: nothing was written in this call (or the buffer is NULL and empty), GP_DIFF gives 0 *)
  assert (E0: opc = 0).
  { apply (optr_inj (a_ob a) opc 0); auto; try lia.
    - intros E. destruct Pob as [(_ & Ez & _)|P]; [lia | rewrite E in P; contradiction].
    - rewrite optr_zero; auto. }
  subst opc. forward. entailer!. }
{ (* different: the buffer is a pointer, and the difference is op's offset *)
  assert (Pp: isptr (a_ob a)).
  { destruct Pob as [(E & _)|P]; auto. exfalso. apply H. rewrite E, optr_null. reflexivity. }
  rewrite !optr_ptr by (intros E; rewrite E in Pp; contradiction).
  forward.
  forward.
  forward.
  { entailer!. apply prop_right. destruct (a_ob a); try contradiction. simpl. destruct (peq b b); [reflexivity | congruence]. }
  replace (force_val (sem_binary_operation' Osub (tptr tschar) (tptr tschar) (offset_val opc (a_ob a))
             (eval_cast (tptr tvoid) (tptr tschar) (a_ob a)))) with (Vlong (Int64.repr opc)).
  2: { rewrite <- (epi_sub_pp0_any_out (a_ob a) opc) by (auto; lia). destruct (a_ob a); try contradiction; reflexivity. }
  rewrite <- !optr_ptr by (intros E; rewrite E in Pp; contradiction).
  entailer!. }
forward.
entailer!.
Qed.

End CM_E3HOut_1.
