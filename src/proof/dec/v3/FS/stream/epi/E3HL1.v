(* FS3 streaming: the epilogue's head, piece: the 16th call without progress, the output not full: no destFull. *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.epi.E3Defs Zstd.proof.dec.v3.FS.stream.epi.E3Vst Zstd.proof.dec.v3.FS.stream.epi.E3T0 Zstd.proof.dec.v3.FS.stream.epi.E3H0.
Local Open Scope logic.

Section CM_E3HL1_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


Lemma head_l1 : forall (Espec: OracleKind) DENT TABS (a: dsa) (k: cst3) (ipc opc: Z) (oc1: list val),
  dsa_ok a -> a_opos a <= opc <= a_osz a -> Zlength oc1 = a_osz a -> opc <> a_osz a ->
  semax epi_Delta0 (hpre DENT TABS a k ipc ipc opc opc oc1 []) ds_l1
    (normal_ret_assert (hpre DENT TABS a k ipc ipc opc opc oc1 [])).
Proof.
intros Espec DENT TABS a k ipc opc oc1 Ha Hop Hloc Eo.
pose proof Ha as (Hbufo & Hbufi & Hstbuf & Hwso & Hwsi & Hwsob & Hrsb & Hdict & Herr & Hopos & Hosz & Hloc0 &
                  Hipos & Hisz & Hlibs & Hbibs & Hstout0 & Hw0 & Hstpos & _).
epi_fstart. unfold ds_l1.
epi_buf_base (a_shob a) (a_osz a) oc1 (a_ob a) Pob.
apply semax_dowhile0_gen.
match goal with |- semax _ _ _ ?Q =>
  let Q' := eval cbv beta iota delta [overridePost loop1_ret_assert] in Q in change Q with Q' end.
abbreviate_semax.
forward.
{ entailer!. apply (optr_tc_val _ _ _ _ Pob). }
forward_if.
{ entailer!. epi_tc_eq (a_W a) (a_shob a) oc1 (a_ob a). }
{ match goal with H: optr opc _ = optr (a_osz a) _ |- _ =>
    apply (optr_inj_buf _ _ _ _ _ Pob) in H; [contradiction|lia..] end. }
{ forward. entailer!. }
Time Qed.

End CM_E3HL1_1.
