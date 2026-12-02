(* FS3 streaming: the epilogue's head, piece: the 16th call without progress, input left: on to the tail. *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.epi.E3Defs Zstd.proof.dec.v3.FS.stream.epi.E3Vst Zstd.proof.dec.v3.FS.stream.epi.E3T0 Zstd.proof.dec.v3.FS.stream.epi.E3H0.
Local Open Scope logic.

Section CM_E3HL2b_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


Lemma head_l2_ok : forall (Espec: OracleKind) DENT TABS BR (a: dsa) (k: cst3) (ipc opc: Z) (oc1: list val) (n: Z),
  dsa_ok a -> a_ipos a <= ipc <= a_isz a -> a_opos a <= opc <= a_osz a -> Zlength oc1 = a_osz a ->
  ipc <> a_isz a -> tail_ok a (k_nfp a k opc n) ipc opc oc1 ->
  semax epi_Delta0 (hpre DENT TABS a (k_nfp a k opc n) ipc ipc opc opc oc1 []) ds_l2
    (overridePost (emid DENT TABS a k ipc opc oc1) (ds_R_x DENT TABS BR a)).
Proof.
intros Espec DENT TABS BR a k ipc opc oc1 n Ha Hip Hop Hloc Ei Pnp.
pose proof Ha as (Hbufo & Hbufi & Hstbuf & Hwso & Hwsi & Hwsob & Hrsb & Hdict & Herr & Hopos & Hosz & Hloc0 &
                  Hipos & Hisz & Hlibs & Hbibs & Hstout0 & Hw0 & Hstpos & _).
unfold emid. epi_fstart. unfold ds_l2.
epi_buf_base (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a) Pib.
apply semax_dowhile0_gen.
match goal with |- semax _ _ _ ?Q =>
  let Q' := eval cbv beta iota delta [overridePost loop1_ret_assert] in Q in change Q with Q' end.
abbreviate_semax.
forward_if.
{ entailer!. epi_tc_eq (a_W a) (a_shb a) (zbytes (a_ibs a)) (a_ib a). }
{ match goal with H: optr ipc _ = optr (a_isz a) _ |- _ =>
    apply (optr_inj_buf _ _ _ _ _ Pib) in H; [contradiction|lia..] end. }
{ forward. Exists n. unfold epi_S. entailer!. }
Time Qed.

End CM_E3HL2b_1.
