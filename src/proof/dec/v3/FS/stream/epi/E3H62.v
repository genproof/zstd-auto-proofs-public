(* FS3 streaming: the epilogue's head, piece: t'62 = (ip == istart) && (op == ostart), when ip == istart. 
   2026-10-24: the temps renamed after F9. *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.epi.E3Defs Zstd.proof.dec.v3.FS.stream.epi.E3Vst Zstd.proof.dec.v3.FS.stream.epi.E3T0 Zstd.proof.dec.v3.FS.stream.epi.E3H0.
Local Open Scope logic.

Section CM_E3H62_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


(* this piece never touches the context's fields: keep it folded *)
Ltac epi_hstart0 :=
  unfold hpre, hS, epi_L; cbn [app]; unfold ds_Delta, epi_Delta0, epi_Delta1, ds_R_x, ds_post_x; abbreviate_semax.
Ltac epi_hend0 := unfold hpre, hS, epi_L; cbn [app]; entailer!.

Lemma head_62_eq : forall (Espec: OracleKind) DENT TABS (a: dsa) (k: cst3) (ipc opc: Z) (oc1: list val),
  dsa_ok a -> a_ipos a <= ipc <= a_isz a -> a_opos a <= opc <= a_osz a -> Zlength oc1 = a_osz a -> ipc = a_ipos a ->
  semax epi_Delta0 (hpre DENT TABS a k ipc ipc opc opc oc1 []) ds_h62
    (normal_ret_assert (hpre DENT TABS a k ipc ipc opc opc oc1
       [temp _t'74 (Val.of_bool (andb (ipc =? a_ipos a) (opc =? a_opos a)))])).
Proof.
intros Espec DENT TABS a k ipc opc oc1 Ha Hip Hop Hloc Hc.
pose proof Ha as (Hbufo & Hbufi & Hstbuf & Hwso & Hwsi & Hwsob & Hrsb & Hdict & Herr & Hopos & Hosz & Hloc0 &
                  Hipos & Hisz & Hlibs & Hbibs & Hstout0 & Hw0 & Hstpos & _).
epi_hstart0. unfold ds_h62.
epi_buf_base (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a) Pib.
epi_buf_base (a_shob a) (a_osz a) oc1 (a_ob a) Pob.
forward_if (temp _t'74 (Val.of_bool (andb (ipc =? a_ipos a) (opc =? a_opos a)))).
{ entailer!. epi_tc_eq (a_W a) (a_shb a) (zbytes (a_ibs a)) (a_ib a). }
{ forward.
  { entailer!. apply (optr_tc_val _ _ _ _ Pob). }
  forward.
  { entailer!. epi_tc_eq (a_W a) (a_shob a) oc1 (a_ob a). }
  entailer!.
  try rewrite Hc; rewrite Z.eqb_refl. simpl andb.
  rewrite (optr_cmp_eq _ _ _ _ _ Pob) by lia.
  destruct (opc =? a_opos a); reflexivity. }
{ exfalso. match goal with H: optr ipc _ <> optr (a_ipos a) _ |- _ => apply H; rewrite Hc; reflexivity end. }
Time Qed.

End CM_E3H62_1.
