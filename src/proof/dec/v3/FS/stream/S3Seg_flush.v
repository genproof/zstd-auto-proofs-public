(* FS3 streaming: case zdss_flush (template v2 StreamSeg_flush.v), with the exact claim: the loop invariant after the
   flush carries S3Main.ex_call, the model's iteration ExStream.st_flush (flush/S3FlushX.v: a complete flush goes on
   at zdss_read, the ring restarted or not; an incomplete one stops the loop). *)
Require Import Zstd.proof.dec.v3.FS.stream.S3RetStmts Zstd.proof.dec.v3.FS.stream.S3ModelStmts.
Require Import Zstd.proof.dec.v3.FS.stream.flush.S3FlushLem Zstd.proof.dec.v3.FS.stream.flush.S3FlushLeaf.
Require Import Zstd.proof.dec.v3.FS.stream.S3XKit Zstd.proof.dec.v3.FS.stream.flush.S3FlushX.
Local Open Scope logic.

(* the caller's output buffer when its base is not NULL *)
Lemma mbuf_ne sh n c p : p <> nullval -> mbuf sh n c p = data_at sh (tarray tuchar n) c p.
Proof. intros Hp. unfold mbuf. rewrite if_false by exact Hp. reflexivity. Qed.

(* a leaf where the flush completed: flush_leaf_cpl *)
Ltac flush_leaf wrv :=
  (* back to the loop invariant's form: the output as mbuf, the pointers into it as optr *)
  (* (at a NULL base, the empty output already is in that form) *)
  first [ match goal with Hp: a_ob ?a <> nullval, Hl: Zlength (w_oc _) = a_osz ?a |- _ =>
            rewrite <- !(optr_ptr _ _ Hp); rewrite Hl; rewrite <- (mbuf_ne _ _ _ _ Hp) end
        | match goal with Hl: Zlength (w_oc _) = a_osz ?a |- _ => rewrite Hl end ];
  try match goal with Hx: Int64.eq (Int64.repr _) (Int64.repr _) = true |- _ => apply Int64.same_if_eq in Hx end;
  match goal with Hx: Int64.repr ?m = Int64.repr (?oend - ?ostart) |- _ =>
    assert (m = oend - ostart) by (apply vlong_inj; [rep_lia | rep_lia | unfold vlong; rewrite Hx; reflexivity])
  end;
  match goal with Hd: ?m = Z.min _ _ |- _ => clear Hd; subst m end;
  rewrite ?add64_repr in *;
  try (match goal with |- context [?os + (?oe - ?os)] =>
    assert (Eo: os + (oe - os) = oe) by lia; rewrite Eo in * end);
  match goal with Hfh: fs_fParams _ = fh_val (fh_adj ?h ?b) |- _ =>
    eapply (flush_leaf_cpl _ _ _ _ _ _ _ h b _ _ wrv) end;
  try eassumption; try lia;
  [ .. | let d := fresh "d" in let Hd := fresh "Hd" in
         intros d Hd; unfold ds_LI_L in Hd;
         try match goal with Hn: forall k, optr k (a_ob _) = nullval |- _ => rewrite !Hn in Hd end;
         repeat (destruct Hd as [<-|Hd]; [simpl; repeat (first [left; reflexivity | right]) |]); destruct Hd ];
  try (intros X; discriminate);
  try (intros _; first [split; assumption | left; assumption | right; lia]).

(* C3 computes the flush's room as GP_DIFF(oend, op), which first compares the two pointers for equality: both
   point into the caller's output buffer (op may be its end), so both are weakly valid there and the comparison is
   defined *)
Local Transparent denote_tc_test_eq.
Lemma arr_tc_test_eq2 : forall W sh n p (v: list val) i j (Q: mpred),
  buf_ok W sh n p -> readable_share sh -> 0 <= i <= n -> 0 <= j <= n -> field_compatible (tarray tuchar n) nil p ->
  (pws_pred W * data_at sh (tarray tuchar n) v p * Q)%logic
  |-- denote_tc_test_eq (offset_val i p) (offset_val j p).
Proof.
intros W sh n p v i j Q Hb Hr Hi Hj Hfc.
assert (Hp: isptr p) by (destruct Hfc; auto).
assert (Hw: forall k, 0 <= k <= n ->
  (pws_pred W * data_at sh (tarray tuchar n) v p * Q)%logic |-- weak_valid_pointer (offset_val k p)).
{ intros k Hk.
  eapply derives_trans; [|apply (extend_weak_valid_pointer _ Q)]. apply sepcon_derives; [|apply derives_refl].
  destruct (zeq n 0).
  - subst n. assert (k = 0) by lia. subst k. rewrite isptr_offset_val_zero by exact Hp.
    eapply derives_trans; [|apply andp_left1, derives_refl]. eapply derives_trans; [|apply Hb].
    apply sepcon_derives; [apply derives_refl | apply data_at_data_at_].
  - destruct p; try contradiction.
    eapply derives_trans; [apply sepcon_derives; [apply TT_right | apply data_at_memory_block] |].
    rewrite sepcon_comm. eapply derives_trans; [|apply (extend_weak_valid_pointer _ TT)].
    apply sepcon_derives; [|apply derives_refl].
    apply memory_block_weak_valid_pointer; [simpl; rewrite Z.max_r by lia; lia | simpl; rewrite Z.max_r by lia; lia |].
    apply readable_nonidentity; auto. }
destruct p; try contradiction.
pose proof (Hw i Hi) as Hwi. pose proof (Hw j Hj) as Hwj. simpl in Hwi, Hwj.
unfold denote_tc_test_eq. simpl. unfold test_eq_ptrs. unfold sameblock. simpl.
destruct (peq b b) as [E | Hn]; [| congruence]. simpl.
apply andp_right; [exact Hwi | exact Hwj].
Qed.
Local Opaque denote_tc_test_eq.

(* the two pointers GP_DIFF(oend, op) compares are offsets into one buffer: they are equal only at the same offset *)
Lemma flush_offset_eq (n i j: Z) (p: val) :
  field_compatible (tarray tuchar n) nil p -> 0 <= i <= n -> 0 <= j <= n -> offset_val i p = offset_val j p -> i = j.
Proof.
intros Hfc Hi Hj E. destruct Hfc as (Hp & _ & Hsz & _). destruct p; try contradiction.
unfold size_compatible in Hsz. simpl sizeof in Hsz. rewrite Z.max_r in Hsz by lia.
simpl in E. assert (E1: Ptrofs.add i0 (Ptrofs.repr i) = Ptrofs.add i0 (Ptrofs.repr j)) by congruence.
apply (f_equal Ptrofs.unsigned) in E1. rewrite !Ptrofs.add_unsigned in E1.
pose proof (Ptrofs.unsigned_range i0).
rewrite (Ptrofs.unsigned_repr i), (Ptrofs.unsigned_repr j) in E1 by rep_lia.
rewrite !Ptrofs.unsigned_repr in E1 by rep_lia. lia.
Qed.

Section CM_S3Seg_flush_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


(* case zdss_flush: no error return; both exits are breaks of the switch *)
Lemma seg_flush_x_ok : MF3 -> RET3x -> seg_case_x 4.
Proof.
intros HMF HRET Espec DENT TABS BR a w R HD HT Ha Hinv Hsmw Hlx Hst HRn HRr Hstart Hentry Hun Hxw.
unfold ds_tail. simpl seq_of_labeled_statement.
unfold ds_LI_L, ds_LI_S, ctx_rep3, ctx_body3, sgroup. Intros.
rename H6 into Hbyc. rename H7 into H6.
assert (Hpmax: sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w)) <= Ptrofs.max_unsigned) by rep_lia.
pose proof (flush_pre _ _ _ _ _ _ _ Hinv Hst) as (Hs1&Hs2&Hip&Hnn&(h&b&Hfh)&ostart&oend&Hos&Hoe&Ho&Hoe2&Hpend).
unfold ring_rep. rewrite if_false by exact Hnn. Intros.
rewrite Hos, Hoe. unfold vlong.
rewrite (H6 Hnn).
pose proof Ha as Ha0. destruct Ha0 as (Hbo&Hbi&_&Hsho&Hshi&Hshob&Hshb&_&_&Hopos&Hosz&Hloc&Hipos&Hisz&Hlibs&Hibs).
pose proof Hinv as Hinv0. destruct Hinv0 as (Hipc&Hopc&Hloc'&Hpre&Hldl&Hdl&Hbdl&Hinv').
assert_PROP (field_compatible (tarray tuchar (sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w)))) nil (sf_inBuff (c3_s (w_k w)))) as Hfc by entailer!.
rewrite (split2_data_at_Tarray_tuchar Ews (sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w))) (sf_inSize (c3_s (w_k w)))) by lia.
rewrite field_address0_offset by auto with field_compatible.
replace (sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w)) - sf_inSize (c3_s (w_k w))) with (sf_outSize (c3_s (w_k w))) by lia.
set (ocs := sublist (sf_inSize (c3_s (w_k w))) (sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w))) (sf_ring (c3_s (w_k w)))) in *.
assert (Hlocs: Zlength ocs = sf_outSize (c3_s (w_k w))) by (subst ocs; rewrite Zlength_sublist; lia).
Intros.
destruct (eq_dec (a_ob a) nullval) as [Hobn | Hobp].
{ (* an empty NULL output buffer: op = oend = NULL, GP_DIFF(oend, op) = 0, ZSTD_limitCopy(NULL, 0, ..) copies
     nothing and op stays NULL; the output stays the invariant's mbuf at its NULL base *)
  assert_PROP (a_osz a = 0 /\ w_oc w = []) as Hoz.
  { rewrite Hobn, mbuf_null. entailer!. }
  destruct Hoz as [Hoz Hocn].
  assert (Hpz: w_opc w = 0) by lia.
  assert (Hon: forall k, optr k (a_ob a) = nullval) by (intros k; rewrite Hobn; apply optr_null).
  rewrite !Hon.
  unfold ds_case_flush.
  destruct R as [Rn Rb Rc Rr]; cbn [RA_normal RA_return] in HRn, HRr; subst Rn Rr.
  unfold switch_ret_assert. cbv beta iota.
  unfold ds_Delta. simplify_func_tycontext. abbreviate_semax.
  forward. forward. forward. forward.
  forward_if (temp _t'67 (Vlong (Int64.repr (a_osz a - w_opc w)))).
  { forward. entailer!. rewrite Hoz, Hpz. reflexivity. }
  { match goal with H: Int64.repr 0 <> Int64.repr 0 |- _ => contradiction H; reflexivity end. }
  forward. forward. forward.
  match goal with |- context [nested_field_offset ?t ?g] =>
    replace (nested_field_offset t g) with (sf_inSize (c3_s (w_k w))) by (unfold nested_field_offset; simpl; lia) end.
  rewrite sub64_repr.
  assert (Hrn: offset_val (sf_inSize (c3_s (w_k w))) (sf_inBuff (c3_s (w_k w))) <> nullval)
    by (destruct (sf_inBuff (c3_s (w_k w))); try contradiction; discriminate).
  change (Tarray tuchar (sf_outSize (c3_s (w_k w))) noattr) with (tarray tuchar (sf_outSize (c3_s (w_k w)))).
  rewrite <- (mbuf_ne Ews _ _ _ Hrn).
  forward_call (a_shob a, a_ob a, w_oc w, w_opc w, a_osz a - w_opc w, Ews,
    offset_val (sf_inSize (c3_s (w_k w))) (sf_inBuff (c3_s (w_k w))), ocs, ostart, oend - ostart).
  1: (rewrite Hobn, if_true by reflexivity; rewrite if_false by assumption; entailer!).
  1: (rewrite Hloc', Hlocs; cancel).
  all: try (split; [intros Hx; contradiction (Hrn Hx) |]).
  all: try (split; [intros _; exact Hpz |]).
  all: try (split; [rewrite Hocn, Zlength_nil; rep_lia |]).
  all: try (apply Forall_sublist; unfold ocs; apply Forall_sublist; exact Hbyc).
  rewrite Hlocs, !(mbuf_ne _ _ _ _ Hrn).
  sep_apply (ring_join Ews (sf_inSize (c3_s (w_k w))) (sf_outSize (c3_s (w_k w))) (sf_ring (c3_s (w_k w)))
    (sf_inBuff (c3_s (w_k w))) H H0 H7 Hfc).
  set (m := Z.min (a_osz a - w_opc w) (oend - ostart)).
  assert (Hm: 0 <= m <= oend - ostart /\ m <= a_osz a - w_opc w) by (subst m; lia).
  forward. forward.
  forward_if (temp _t'69 (optr (w_opc w + m) (a_ob a))).
  { forward. forward. entailer!. }
  { forward. forward. entailer!. all: rewrite Hon; reflexivity. }
  assert (Hmdef: m = Z.min (a_osz a - w_opc w) (oend - ostart)) by reflexivity.
  clearbody m.
  forward. forward. forward. forward_if.
  { (* flush complete *)
    forward. unfold fgroup3, frame_fields. rewrite Hfh. Intros. forward. forward.
    unfold MORE_COMMANDS, abbreviate. apply semax_if_seq. forward_if.
    { forward. forward. forward. forward.
      apply semax_if_seq. forward_if.
      { (* the ring restarts *)
        apply semax_skipbreak_seq2. forward. forward. forward. forward.
        change (Int.signed (Int.repr 0)) with 0.
        flush_leaf true. }
      { forward. flush_leaf false. } }
    { forward. apply semax_if_seq. forward_if.
      { match goal with Hx: Int.repr 0 <> Int.zero |- _ => contradiction Hx; reflexivity end. }
      { forward. flush_leaf false. } } }
  { (* flush incomplete: nothing was written (m = 0) *)
    forward. forward.
    assert (Hmn: m <> oend - ostart)
      by (intro E; match goal with Hx: Int64.repr m <> _ |- _ => apply Hx; rewrite E; reflexivity end).
    assert (Hmv: m = a_osz a - w_opc w) by lia.
    clear Hmdef. subst m.
    assert (Hci: call_inv a (c3_with_s (w_k w) (sf_after (c3_s (w_k w)) zdss_flush (ostart + (a_osz a - w_opc w)) oend))
        (sv_flushed (w_sv w) (a_osz a - w_opc w)) (w_ipc w) (w_opc w + (a_osz a - w_opc w))
        (copy_cells (w_oc w) (w_opc w) (ring_out (c3_s (w_k w))) ostart (a_osz a - w_opc w))
        (w_dl w ++ sublist 0 (a_osz a - w_opc w) (sv_pend (w_sv w))))
      by (apply (flush_post_inc a (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) ostart oend); auto; lia).
    assert (Hxc: ex_call a
             {| w_smw := 0;
                w_k := c3_with_s (w_k w) (sf_after (c3_s (w_k w)) zdss_flush (ostart + (a_osz a - w_opc w)) oend);
                w_sv := sv_flushed (w_sv w) (a_osz a - w_opc w); w_ipc := w_ipc w;
                w_opc := w_opc w + (a_osz a - w_opc w);
                w_oc := copy_cells (w_oc w) (w_opc w) (ring_out (c3_s (w_k w))) ostart (a_osz a - w_opc w);
                w_dl := w_dl w ++ sublist 0 (a_osz a - w_opc w) (sv_pend (w_sv w)) |}).
    { pose proof Ha as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hip0 & _ & Hil & Hib & _).
      pose proof Hci as (_ & _ & _ & _ & _ & _ & Hbdl' & _).
      eapply (flush_x_inc a w _ (sv_pend (w_sv w)) ostart oend); try eassumption; try reflexivity; try lia. }
    unfold ds_inv_x;
    Exists {| w_smw := 0;
              w_k := c3_with_s (w_k w) (sf_after (c3_s (w_k w)) zdss_flush (ostart + (a_osz a - w_opc w)) oend);
              w_sv := sv_flushed (w_sv w) (a_osz a - w_opc w); w_ipc := w_ipc w;
              w_opc := w_opc w + (a_osz a - w_opc w);
              w_oc := copy_cells (w_oc w) (w_opc w) (ring_out (c3_s (w_k w))) ostart (a_osz a - w_opc w);
              w_dl := w_dl w ++ sublist 0 (a_osz a - w_opc w) (sv_pend (w_sv w)) |};
    unfold ds_LI_Px, ds_LI_L, ds_LI_S, ctx_rep3, ctx_body3, sgroup, ring_rep;
    cbn [w_smw w_k w_sv w_ipc w_opc w_oc w_dl c3_with_s c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set
         sf_after sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize sf_outStart sf_outEnd sf_lhSize
         sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring sf_mem sf_held];
    (* the flush changes no size: the allocator has given out the same bytes *)
    change (sf_given (sf_after ?s ?st ?os ?oe)) with (sf_given s);
    rewrite if_false by exact Hnn;
    rewrite !Hon;
    rewrite Hst, add64_repr, Hloc', (H6 Hnn); unfold vlong, zdss_flush;
    entailer!;
    repeat match goal with |- _ /\ _ => split end;
    try exact Hxc; try close_lx; try close_en; try close_un;
    try (eapply flush_exit_inc; [exact Hinv | exact Hst | lia | reflexivity | reflexivity |
           cbn [sv_flushed sv_pend]; apply (pend_left_nonnil ocs ostart oend); [exact Ho | lia | exact Hpend | lia]]);
    try (apply (flush_post_inc a (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) ostart oend); auto; lia);
    try apply derives_refl. } }
(* the output buffer is an array: the pointers into it are offsets *)
rewrite !(optr_ptr _ _ Hobp), (mbuf_ne (a_shob a) _ _ _ Hobp).
assert_PROP (field_compatible (tarray tuchar (a_osz a)) nil (a_ob a)) as Hfob by entailer!.
unfold ds_case_flush.
destruct R as [Rn Rb Rc Rr]; cbn [RA_normal RA_return] in HRn, HRr; subst Rn Rr.
unfold switch_ret_assert. cbv beta iota.
unfold ds_Delta. simplify_func_tycontext. abbreviate_semax.
forward. forward. forward. forward.
(* C3: GP_DIFF(oend, op), the caller's room, is 0 when the pointers are equal, oend - op otherwise *)
forward_if (temp _t'67 (Vlong (Int64.repr (a_osz a - w_opc w)))).
{ apply derives_trans with
    (pws_pred (a_W a) * data_at (a_shob a) (tarray tuchar (a_osz a)) (w_oc w) (a_ob a) * TT)%logic; [cancel|].
  apply arr_tc_test_eq2; auto; lia. }
{ forward. entailer!.
  match goal with Hx: offset_val (a_osz a) (a_ob a) = offset_val (w_opc w) (a_ob a) |- _ =>
    apply (flush_offset_eq (a_osz a)) in Hx; [| auto | lia | lia] end.
  replace (a_osz a - w_opc w) with 0 by lia. reflexivity. }
{ forward. forward.
  { entailer!. apply prop_right. destruct (a_ob a); try (destruct Hfob; contradiction). simpl. unfold sameblock.
    simpl. destruct (peq b0 b0); [reflexivity | congruence]. }
  entailer!. clear - Hfob Hopc Hopos Hosz. destruct (a_ob a); try (destruct Hfob; contradiction).
  unfold sem_sub_pp; simpl. rewrite if_true by auto. simpl. rewrite ptr_diff_char by rep_lia. reflexivity. }
forward. forward. forward.
match goal with |- context [nested_field_offset ?t ?g] =>
  replace (nested_field_offset t g) with (sf_inSize (c3_s (w_k w))) by (unfold nested_field_offset; simpl; lia) end.
rewrite sub64_repr.
(* ZSTD_limitCopy takes its two buffers as mbuf: here both are arrays *)
assert (Hrn: offset_val (sf_inSize (c3_s (w_k w))) (sf_inBuff (c3_s (w_k w))) <> nullval)
  by (destruct (sf_inBuff (c3_s (w_k w))); try contradiction; discriminate).
rewrite <- (mbuf_ne (a_shob a) _ _ _ Hobp).
change (Tarray tuchar (sf_outSize (c3_s (w_k w))) noattr) with (tarray tuchar (sf_outSize (c3_s (w_k w)))).
rewrite <- (mbuf_ne Ews _ _ _ Hrn).
forward_call (a_shob a, a_ob a, w_oc w, w_opc w, a_osz a - w_opc w, Ews,
  offset_val (sf_inSize (c3_s (w_k w))) (sf_inBuff (c3_s (w_k w))), ocs, ostart, oend - ostart).
1: (rewrite !if_false by assumption; entailer!).
1: (rewrite Hloc', Hlocs; cancel).
(* the flushed bytes are defined: the ring holds bytes *)
all: try (split; [intros Hx; contradiction (Hrn Hx) |]).
all: try (apply Forall_sublist; unfold ocs; apply Forall_sublist; exact Hbyc).
rewrite Hlocs, !(mbuf_ne _ _ _ _ Hobp), !(mbuf_ne _ _ _ _ Hrn).
sep_apply (ring_join Ews (sf_inSize (c3_s (w_k w))) (sf_outSize (c3_s (w_k w))) (sf_ring (c3_s (w_k w)))
  (sf_inBuff (c3_s (w_k w))) H H0 H7 Hfc).
set (m := Z.min (a_osz a - w_opc w) (oend - ostart)).
assert (Hm: 0 <= m <= oend - ostart /\ m <= a_osz a - w_opc w) by (subst m; lia).
forward. forward.
forward_if (temp _t'69 (offset_val (w_opc w + m) (a_ob a))).
{ apply derives_trans with (pws_pred (a_W a) * data_at (a_shob a) (tarray tuchar (Zlength (w_oc w)))
     (copy_cells (w_oc w) (w_opc w) ocs ostart m) (a_ob a) * TT)%logic; [cancel|].
  rewrite Hloc'. apply arr_tc_test; auto; lia. }
{ forward. forward. entailer!. }
{ match goal with H: _ = nullval |- _ => rename H into Hf end.
  destruct (a_ob a); try (destruct Hfob; contradiction). discriminate. }
assert (Hmdef: m = Z.min (a_osz a - w_opc w) (oend - ostart)) by reflexivity.
clearbody m.
forward. forward. forward. forward_if.
{ (* flush complete *)
  forward. unfold fgroup3, frame_fields. rewrite Hfh. Intros. forward. forward.
  unfold MORE_COMMANDS, abbreviate. apply semax_if_seq. forward_if.
  { forward. forward. forward. forward.
    apply semax_if_seq. forward_if.
    { (* the ring restarts *)
      apply semax_skipbreak_seq2. forward. forward. forward. forward.
      change (Int.signed (Int.repr 0)) with 0.
      flush_leaf true. }
    { forward. flush_leaf false. } }
  { forward. apply semax_if_seq. forward_if.
    { match goal with Hx: Int.repr 0 <> Int.zero |- _ => contradiction Hx; reflexivity end. }
    { forward. flush_leaf false. } } }
{ (* flush incomplete *)
  forward. forward.
  assert (Hmn: m <> oend - ostart)
    by (intro E; match goal with Hx: Int64.repr m <> _ |- _ => apply Hx; rewrite E; reflexivity end).
  assert (Hmv: m = a_osz a - w_opc w) by lia.
  clear Hmdef. subst m.
  assert (Hci: call_inv a (c3_with_s (w_k w) (sf_after (c3_s (w_k w)) zdss_flush (ostart + (a_osz a - w_opc w)) oend))
      (sv_flushed (w_sv w) (a_osz a - w_opc w)) (w_ipc w) (w_opc w + (a_osz a - w_opc w))
      (copy_cells (w_oc w) (w_opc w) (ring_out (c3_s (w_k w))) ostart (a_osz a - w_opc w))
      (w_dl w ++ sublist 0 (a_osz a - w_opc w) (sv_pend (w_sv w))))
    by (apply (flush_post_inc a (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) ostart oend); auto; lia).
  assert (Hxc: ex_call a
           {| w_smw := 0;
              w_k := c3_with_s (w_k w) (sf_after (c3_s (w_k w)) zdss_flush (ostart + (a_osz a - w_opc w)) oend);
              w_sv := sv_flushed (w_sv w) (a_osz a - w_opc w); w_ipc := w_ipc w;
              w_opc := w_opc w + (a_osz a - w_opc w);
              w_oc := copy_cells (w_oc w) (w_opc w) (ring_out (c3_s (w_k w))) ostart (a_osz a - w_opc w);
              w_dl := w_dl w ++ sublist 0 (a_osz a - w_opc w) (sv_pend (w_sv w)) |}).
  { pose proof Ha as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hip0 & _ & Hil & Hib & _).
    pose proof Hci as (_ & _ & _ & _ & _ & _ & Hbdl' & _).
    eapply (flush_x_inc a w _ (sv_pend (w_sv w)) ostart oend); try eassumption; try reflexivity; try lia. }
  unfold ds_inv_x;
  Exists {| w_smw := 0;
            w_k := c3_with_s (w_k w) (sf_after (c3_s (w_k w)) zdss_flush (ostart + (a_osz a - w_opc w)) oend);
            w_sv := sv_flushed (w_sv w) (a_osz a - w_opc w); w_ipc := w_ipc w;
            w_opc := w_opc w + (a_osz a - w_opc w);
            w_oc := copy_cells (w_oc w) (w_opc w) (ring_out (c3_s (w_k w))) ostart (a_osz a - w_opc w);
            w_dl := w_dl w ++ sublist 0 (a_osz a - w_opc w) (sv_pend (w_sv w)) |};
  unfold ds_LI_Px, ds_LI_L, ds_LI_S, ctx_rep3, ctx_body3, sgroup, ring_rep;
  cbn [w_smw w_k w_sv w_ipc w_opc w_oc w_dl c3_with_s c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set
       sf_after sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize sf_outStart sf_outEnd sf_lhSize
       sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring sf_mem sf_held];
  (* the flush changes no size: the allocator has given out the same bytes *)
  change (sf_given (sf_after ?s ?st ?os ?oe)) with (sf_given s);
  rewrite if_false by exact Hnn;
  rewrite !(optr_ptr _ _ Hobp), (mbuf_ne (a_shob a) _ _ _ Hobp);
  rewrite Hst, add64_repr, Hloc', (H6 Hnn); unfold vlong, zdss_flush;
  entailer!;
  repeat match goal with |- _ /\ _ => split end;
  try exact Hxc; try close_lx; try close_en; try close_un;
  try (eapply flush_exit_inc; [exact Hinv | exact Hst | lia | reflexivity | reflexivity |
         cbn [sv_flushed sv_pend]; apply (pend_left_nonnil ocs ostart oend); [exact Ho | lia | exact Hpend | lia]]);
  try (apply (flush_post_inc a (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) ostart oend); auto; lia). }
Qed.

End CM_S3Seg_flush_1.
