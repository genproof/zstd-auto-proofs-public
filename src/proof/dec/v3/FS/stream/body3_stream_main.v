(* FS3 streaming: the body of ZSTD_decompressStream from its pieces (template v2 body_stream_main.v). *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.main3.ds_body3.
Require Import Zstd.proof.zstd.NullBufOk.
Local Open Scope logic.

Section CM_body3_stream_main_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.

(* The prologue, then the loop `while (someMoreWork) switch (streamStage)` (one iteration: ds_body3_ok), then the
   epilogue, for the arguments A of one call.  The buffers are the caller's (mbuf: NULL with no bytes when empty). *)
Lemma ds_after_pro_m : forall (Espec: OracleKind) DENT TABS BR (A: dsa),
  seg_prologue_x -> (forall k, 0 <= k <= 4 -> seg_case_x k) -> seg_epilogue_x ->
  DENT_OK DENT -> TABS_OK TABS -> dsa_ok A ->
  semax (ds_Delta DENT TABS BR)
    (PROP ()
     LOCAL (lvar _op (tptr tschar) (a_vop A); gvars (a_gv A); temp _zds (a_d A);
            temp _output (a_outp A); temp _input (a_inp A))
     SEP (data_at_ Tsh (tptr tschar) (a_vop A); pws_pred (a_W A); mem_mgr (a_gv A); zstd_globals (a_gv A);
          DC3x DENT TABS SR3 BR (a_gv A) (a_d A) (a_st A);
          dict_res (DD3x DENT) (a_gv A) Ews (dc_dict (a_st A));
          set_res (DD3x DENT) (a_gv A) Ews (dc_set (a_st A)) (dc_dict (a_st A));
          data_at (a_sho A) t_outBuffer (a_obf A, (Vlong (Int64.repr (a_osz A)), Vlong (Int64.repr (a_opos A)))) (a_outp A);
          data_at (a_shi A) t_inBuffer (a_ibf A, (Vlong (Int64.repr (a_isz A)), Vlong (Int64.repr (a_ipos A)))) (a_inp A);
          mbuf (a_shob A) (a_osz A) (a_oc A) (a_ob A);
          mbuf (a_shb A) (a_isz A) (zbytes (a_ibs A)) (a_ib A)))
    (ds_prologue (Ssequence ds_loop ds_epilogue)) (ds_R_x DENT TABS BR A).
Proof.
intros Espec DENT TABS BR A Hpro Hcase Hepi HD HT HA.
apply (Hpro Espec DENT TABS BR A (Ssequence ds_loop ds_epilogue) HD HT HA).
intros w0 Hinv0 Hw0 Hex0 Hstart Hexit0 Hentry0 Hun0 Hx0.
unfold ds_Delta, ds_loop. simplify_func_tycontext.
forward_while (EX w: lw, PROPx (ds_LI_Px A w) (LOCALx (ds_LI_L A w) (SEPx (ds_LI_S DENT TABS A w)))).
- Exists w0. unfold ds_LI_Px, ds_LI_L, ds_LI_S. entailer!.
  all: try (unfold exit_ok; intros Hx; rewrite Hw0 in Hx; discriminate).
  all: try exact Hexit0. all: try exact Hentry0. all: try exact Hun0. all: try exact Hx0.
- unfold ds_LI_L, ds_LI_S. entailer!.
- (* the loop body: read streamStage, dispatch *)
  eapply (ds_body3_ok Espec DENT TABS BR A w POSTCONDITION Hcase HD HT HA Hstart); try eassumption; reflexivity.
- (* after the loop *)
  match goal with Hc: call_inv A (w_k w) _ _ _ _ _ |- _ => rename Hc into Hinv end.
  match goal with Hc: w_smw w = 0 \/ w_smw w = 1 |- _ => rename Hc into Hsmw end.
  assert (Hsmw0: w_smw w = 0) by (destruct Hsmw as [Hz|Ho]; [exact Hz | rewrite Ho in HRE; discriminate]).
  match goal with Hc: exit_ok A w |- _ => rename Hc into Hexit end.
  match goal with Hc: untouched_ok A w |- _ => rename Hc into Hun end.
  match goal with Hc: ex_call A w |- _ => rename Hc into Hx end.
  apply (Hepi Espec DENT TABS BR A w HD HT HA Hinv Hsmw0 Hstart Hexit Hun Hx).
Qed.

(* The body (against its full specification, stream_exact included) for the caller's arguments as they are: C3
   computes with the caller's pointers (a NULL buffer keeps its NULL base, NULL - NULL by GP_DIFF), so the pieces
   get the caller's witnesses W and the buffers as mbuf.  An empty buffer at NULL needs no witness of its own:
   NULL is weakly valid. *)
Lemma body3_stream_main_of_segs :
  seg_prologue_x -> (forall k, 0 <= k <= 4 -> seg_case_x k) -> seg_epilogue_x ->
  stream_body3 (fun DENT TABS BR => ZSTD_decompressStream_spec (DC3x DENT TABS SR3 BR) (DD3x DENT)).
Proof.
intros Hpro Hcase Hepi DENT TABS BR HD HT.
exists f_ZSTD_decompressStream; split; [reflexivity | split; [reflexivity | ]].
start_function.
unfold MORE_COMMANDS, abbreviate.
match goal with |- semax _ _ (Ssequence ?a ?b) _ =>
  change (Ssequence a b) with (ds_prologue (Ssequence ds_loop ds_epilogue)) end.
assert_PROP (ob <> nullval -> isptr ob) as Hob.
{ unfold mbuf at 1. destruct (eq_dec ob nullval) as [E | E].
  - apply prop_right; intros N; contradiction.
  - entailer!. }
pose (A := {| a_W := W; a_gv := gv; a_d := d; a_st := st; a_outp := outp; a_inp := inp; a_sho := sho;
              a_shi := shi; a_shob := shob; a_obf := ob; a_osz := osz; a_opos := opos; a_oc := oc;
              a_shb := shb; a_ibf := ib; a_isz := isz; a_ipos := ipos; a_ibs := ibs; a_vop := v_op |}).
assert_PROP (cmem_ok (dc_mem st)) as Hmem.
{ unfold DC3x, DC3_of. Intros k. match goal with Hb: base_rel3 st k |- _ =>
    destruct (base_rel3_mem st k Hb) as (Em & _) end.
  rewrite <- Em. unfold ctx_rep3, ctx_body3, sgroup, mgroup. Intros. entailer!. }
assert (HA: dsa_ok A).
{ unfold dsa_ok; simpl. unfold a_ob, a_ib; simpl.
  match goal with Hb: buf_ok W shob _ ob |- _ => pose proof (buf_ok_base gv W shob osz ob Hb) as Hbo end.
  match goal with Hb: buf_ok W shb _ ib |- _ => pose proof (buf_ok_base gv W shb isz ib Hb) as Hbi end.
  assert (F6: osz = 0 -> (pws_pred W |-- weak_valid_pointer (nbase gv ob))).
  { intros E. unfold nbase. destruct (eq_dec ob nullval) as [N | N].
    - subst ob. eapply derives_trans; [apply valid_pointer_null | apply valid_pointer_weak].
    - assert (Hb0: buf_ok W shob 0 ob) by (rewrite <- E; exact Hbo).
      eapply derives_trans; [| eapply derives_trans; [exact Hb0 | apply andp_left1, derives_refl]].
      rewrite (data_at__tuchar_zero_array_eq shob ob (Hob N)), sepcon_emp. apply derives_refl. }
  repeat match goal with Hx: dc_stable st = true -> _ /\ _ |- _ =>
    let H1 := fresh in let H2 := fresh in
    assert (H1: dc_stable st = true -> opos = Zlength (ss_out (dc_ss st))) by (intro E; apply (proj1 (Hx E)));
    assert (H2: dc_stable st = true -> sublist 0 opos oc = zbytes (ss_out (dc_ss st))) by (intro E; apply (proj2 (Hx E)));
    clear Hx end.
  tauto. }
apply (semax_post (ds_R_x DENT TABS BR A)).
- unfold ds_R_x; simpl; intros; apply andp_left2; normalize; apply FF_left.
- unfold ds_R_x; simpl; intros; apply andp_left2; normalize; apply FF_left.
- unfold ds_R_x; simpl; intros; apply andp_left2; normalize; apply FF_left.
- (* the return: ds_post_x for A is the specification's postcondition *)
  intros vl rho. unfold ds_R_x, ds_post_x. simpl. apply andp_left2. apply sepcon_derives; [| apply derives_refl].
  destruct vl as [v |]; simpl bind_ret; [| apply derives_refl].
  apply andp_derives; [apply derives_refl |]. unfold liftx; simpl.
  unfold a_ob, a_ib, nbase. unfold A; cbn [a_W a_gv a_d a_st a_outp a_inp a_sho a_shi a_shob a_obf a_osz a_opos a_oc a_shb a_ibf a_isz a_ipos a_ibs a_vop].
  unfold lift; simpl. generalize (env_set (globals_only rho) ret_temp v); intro rho'.
  Intros r opos' ipos' oc' st'. Exists r opos' ipos' oc' st'.
  unfold PROPx, LOCALx, SEPx; simpl. entailer!.
- eapply semax_pre; [| apply (ds_after_pro_m Espec DENT TABS BR A Hpro Hcase Hepi HD HT HA)].
  unfold a_ob, a_ib, nbase. unfold A; cbn [a_W a_gv a_d a_st a_outp a_inp a_sho a_shi a_shob a_obf a_osz a_opos a_oc a_shb a_ibf a_isz a_ipos a_ibs a_vop].
  entailer!.
Qed.

End CM_body3_stream_main_1.
