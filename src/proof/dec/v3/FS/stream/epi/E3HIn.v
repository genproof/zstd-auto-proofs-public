(* FS3 streaming: the epilogue's head, piece: input->pos = GP_DIFF(ip, input->src).  The code re-reads
   input->src and tests ip == input->src before it subtracts (GP_DIFF: NULL - NULL is undefined in CompCert);
   the buffer may be NULL when it is empty (C3): then ip and input->src are both NULL and the equal arm gives 0;
   two different pointers are in one caller's buffer, and the difference is ip's offset.  The temps src
   and dst of the loop invariant are kept along. *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.epi.E3Defs Zstd.proof.dec.v3.FS.stream.epi.E3Vst Zstd.proof.dec.v3.FS.stream.epi.E3T0 Zstd.proof.dec.v3.FS.stream.epi.E3H0.
Local Open Scope logic.

Section CM_E3HIn_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


(* epi_sub_pp0 for any buffer offset up to PTRDIFF_MAX: ip - istart of a caller's buffer of any size *)
Lemma epi_sub_pp0_any : forall p i, isptr p -> 0 <= i <= 2 ^ 63 - 1 ->
  force_val (sem_sub_pp tschar (offset_val i p) p) = Vlong (Int64.repr i).
Proof.
intros p i Hp Hi. destruct p; try contradiction.
unfold sem_sub_pp; simpl. rewrite if_true by auto. simpl. f_equal.
rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l. rewrite Ptrofs.divs_one by reflexivity.
unfold Vptrofs. unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma head_in : forall (Espec: OracleKind) DENT TABS (a: dsa) (k: cst3) (ipc opc: Z) (oc1: list val),
  dsa_ok a -> a_ipos a <= ipc <= a_isz a ->
  semax epi_Delta0 (hpre DENT TABS a k ipc (a_ipos a) (a_opos a) opc oc1 [temp _src (a_ib a); temp _dst (a_ob a)]) ds_h1
    (normal_ret_assert (hpre DENT TABS a k ipc ipc (a_opos a) opc oc1 [temp _src (a_ib a); temp _dst (a_ob a)])).
Proof.
intros Espec DENT TABS a k ipc opc oc1 Ha Hip.
pose proof Ha as (Hbufo & Hbufi & Hstbuf & Hwso & Hwsi & Hwsob & Hrsb & Hdict & Herr & Hopos & Hosz & Hloc0 &
                  Hipos & Hisz & Hlibs & Hbibs & Hstout0 & Hw0 & Hstpos & _).
epi_fstart. unfold ds_h1.
assert_PROP ((a_ib a = nullval /\ a_isz a = 0 /\ zbytes (a_ibs a) = []) \/ isptr (a_ib a)) as Pib
  by (sep_apply (mbuf_cases (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a)); entailer!).
assert (Pib0: a_ib a = nullval \/ isptr (a_ib a)) by tauto.
change (a_ibf a) with (a_ib a).
forward.
match goal with |- semax _ (PROPx _ (LOCALx (_ :: ?L) (SEPx ?S))) _ _ =>
  forward_if (PROPx [] (LOCALx (temp _t'72 (Vlong (Int64.repr ipc)) :: L) (SEPx S))) end.
{ (* ip == input->src: two NULLs, or two pointers into the caller's buffer *)
  replace (denote_tc_test_eq (optr ipc (a_ib a)) (a_ib a))
    with (denote_tc_test_eq (optr ipc (a_ib a)) (optr 0 (a_ib a))) by (rewrite optr_zero; auto).
  apply epi_tc_test_eq_o; auto.
  - epi_wvp_o (a_W a) (a_shb a) (zbytes (a_ibs a)) (a_ib a).
  - epi_wvp_o (a_W a) (a_shb a) (zbytes (a_ibs a)) (a_ib a). }
{ (* equal: nothing was read in this call (or the buffer is NULL and empty), GP_DIFF gives 0 *)
  assert (E0: ipc = 0).
  { apply (optr_inj (a_ib a) ipc 0); auto; try lia.
    - intros E. destruct Pib as [(_ & Ez & _)|P]; [lia | rewrite E in P; contradiction].
    - rewrite optr_zero; auto. }
  subst ipc. forward. entailer!. }
{ (* different: the buffer is a pointer, and the difference is ip's offset *)
  assert (Pp: isptr (a_ib a)).
  { destruct Pib as [(E & _)|P]; auto. exfalso. apply H. rewrite E, optr_null. reflexivity. }
  rewrite !optr_ptr by (intros E; rewrite E in Pp; contradiction).
  forward.
  forward.
  { entailer!. apply prop_right. destruct (a_ib a); try contradiction. simpl. destruct (peq b b); [reflexivity | congruence]. }
  replace (force_val (sem_binary_operation' Osub (tptr tschar) (tptr tschar) (offset_val ipc (a_ib a))
             (eval_cast (tptr tvoid) (tptr tschar) (a_ib a)))) with (Vlong (Int64.repr ipc)).
  2: { rewrite <- (epi_sub_pp0_any (a_ib a) ipc) by (auto; lia). destruct (a_ib a); try contradiction; reflexivity. }
  rewrite <- !optr_ptr by (intros E; rewrite E in Pp; contradiction).
  entailer!. }
forward.
entailer!.
Qed.

End CM_E3HIn_1.
