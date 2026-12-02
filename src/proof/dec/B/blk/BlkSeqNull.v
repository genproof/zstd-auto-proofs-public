(* LOOP: the sequence decoders' bodies on an empty output given as NULL, and the join of the two cases.

   C3 passes an empty dst given as NULL (capacity 0) down to ZSTD_decompressSequences / ...SplitLitBuffer / ...Long
   (BlkIface.seqs_spec: dv = NULL, oa_cap o = 0, no literals; then there are no sequences either).  The three _body
   functions then take the short path: `if (nbSeq)` is skipped, the last literals are 0 bytes
   (`lastLLSize > GP_DIFF(oend, op)` is 0 > 0 with oend = op = NULL), `if (op != NULL)` skips the copy, and the
   result is GP_DIFF(op, ostart) = 0.  Nothing is written; the literal fields become scratch.

   seqs_spec is split by the place of dst into seqs_spec_dst (dst in the output array: the bodies' proofs against
   seqs_spec_arr, through funspec_sub) and seqs_spec_null (dst NULL: proved here); seqs_join joins them
   (BlkCases.semax_body_by_cases). *)
Require Export Zstd.proof.dec.B.blk.BlkSeqLoopCommon.
Require Import Zstd.proof.dec.B.blk.BlkCases Zstd.proof.dec.B.blk.BlkGpDiff.
Require Import Zstd.proof.model.ExBlock.
Local Open Scope logic.

(* seqs_spec with dst in the output array *)
Definition seqs_spec_dst (allowed: litloc -> Prop) : funspec :=
  WITH gv: globals, p: val, fs: fstate, ox: option ddx, os: option (fse_table * fse_table * fse_table),
       fe: Z, rep: Z * Z * Z, l: litloc, lits: list Z, lxb: list Z, nbSeq: Z, bsm: Z,
       W: list ptr_witness, o: outarr, i: inwin, h: hctx, dv: val
  PRE [ tptr t_dctx, tptr tvoid, tulong, tptr tvoid, tulong, tint, tint ]
    PROP (outarr_ok o; inwin_ok i; allowed l; lits_at l (oa_c o) (oa_d o) (oa_cap o) i lits;
          0 <= bsm <= ZSTD_BLOCKSIZE_MAX; Zlength lits <= bsm;
          0 <= nbSeq <= LONGNBSEQ + 65535; nbSeq > 0 -> os <> None /\ 0 < oa_cap o;
          seqs_ok os; rep_ok rep; fe = 0 \/ fe = 1;
          oa_cap o = 0 -> (pws_pred W |-- weak_valid_pointer dv);
          0 < oa_cap o -> layout_ok fs (oa_base o) (oa_N o) (oa_d o) (hc_ps h) (hc_ext h);
          hist_ptrs_ok fs o (hc_ext h);
          lit_pos l (oa_d o) (oa_cap o) bsm (Zlength lits); ext0_ok W fs (hc_ext h);
          dv = offset_val (oa_d o) (oa_base o);
          (* what the copies read is defined (memcpy and memmove are libc.c's byte loops): the history, the
             32 cells after the literals in the output array *)
          hist_def (oa_c o) (oa_d o) (hc_ps h) (hc_ext h); lit_slack_def l (oa_c o) (Zlength lits))
    PARAMS (p; dv; Vlong (Int64.repr (oa_cap o));
            offset_val (iw_off i) (iw_base i); Vlong (Int64.repr (Zlength (iw_s i)));
            Vint (Int.repr nbSeq); Vint (Int.repr 0))
    GLOBALS (gv)
    SEP (zstd_globals gv; pws_pred W; frame_fields p fs; tabs_seq gv p ox os fe; dent_of dent_def gv ox;
         field_at Ews t_dctx (DOT _entropy DOT _rep) (rep_vals rep) p;
         litfields p (oa_base o) (iw_base i) l lits lxb;
         data_at (oa_sh o) (tarray tuchar (oa_N o)) (oa_c o) (oa_base o);
         data_at (iw_sh i) (tarray tuchar (iw_N i)) (iw_c i) (iw_base i); ext_res (hc_ext h))
  POST [ tulong ]
    EX r: Z, EX oc': list val, EX rep': Z * Z * Z,
    PROP (0 <= r <= Int64.max_unsigned; Zlength oc' = oa_N o; rep_ok rep';
          unchanged_outside (oa_c o) oc' (oa_d o) (oa_d o + oa_cap o);
          is_error_code r = false ->
            r <= oa_cap o /\
            unchanged_outside (oa_c o) oc' (oa_d o) (oa_d o + Z.min (oa_cap o) (r + WILDCOPY_OVERLENGTH)) /\
            (hist_def (oa_c o) (oa_d o) (hc_ps h) (hc_ext h) ->
             (ext_clean (oa_d o) (oa_cap o) (hc_ext h) \/ (r <= bsm /\ ext_far (oa_d o) (oa_cap o) bsm (hc_ext h))) ->
               exists cnt, sublist (oa_d o) (oa_d o + r) oc' = zbytes cnt /\ bytes_ok cnt);
          oa_cap o = 0 \/
          (hist_view (oa_c o) (oa_d o) (hc_ps h) (hc_ext h) (hc_hist h) (hc_out h) (hc_wsize h) /\
           ext_clear (oa_d o) (hc_ps h) (oa_cap o) bsm (hc_ext h) (hc_hist h) (hc_out h) (hc_wsize h)) ->
          match seqs_model os (iw_s i) nbSeq rep (hc_hist h) (hc_out h) lits (hc_wsize h) with
          | Some (cnt, rep2) =>
              Zlength cnt <= bsm ->
              (is_error_code r = false /\ r = Zlength cnt /\ sublist (oa_d o) (oa_d o + r) oc' = zbytes cnt /\
               rep' = rep2) \/
              (is_error_code r = true /\ oa_cap o < Zlength cnt)
          | None => True
          end;
          is_error_code r = true -> dec_err r;
          byte_cells (oa_c o) -> byte_cells (iw_c i) -> ext_bytes (hc_ext h) -> byte_cells oc';
          seqs_exact os rep l lits lxb nbSeq o i h r oc' rep')
    RETURN (Vlong (Int64.repr r))
    SEP (zstd_globals gv; pws_pred W; frame_fields p fs;
         tabs_seq gv p ox os (if nbSeq =? 0 then fe else 1); dent_of dent_def gv ox;
         field_at Ews t_dctx (DOT _entropy DOT _rep) (rep_vals rep') p; lit_scratch_x p lxb;
         data_at (oa_sh o) (tarray tuchar (oa_N o)) oc' (oa_base o);
         data_at (iw_sh i) (tarray tuchar (iw_N i)) (iw_c i) (iw_base i); ext_res (hc_ext h)).

(* seqs_spec with dst NULL (capacity 0, no literals) *)
Definition seqs_spec_null (allowed: litloc -> Prop) : funspec :=
  WITH gv: globals, p: val, fs: fstate, ox: option ddx, os: option (fse_table * fse_table * fse_table),
       fe: Z, rep: Z * Z * Z, l: litloc, lits: list Z, lxb: list Z, nbSeq: Z, bsm: Z,
       W: list ptr_witness, o: outarr, i: inwin, h: hctx, dv: val
  PRE [ tptr t_dctx, tptr tvoid, tulong, tptr tvoid, tulong, tint, tint ]
    PROP (outarr_ok o; inwin_ok i; allowed l; lits_at l (oa_c o) (oa_d o) (oa_cap o) i lits;
          0 <= bsm <= ZSTD_BLOCKSIZE_MAX; Zlength lits <= bsm;
          0 <= nbSeq <= LONGNBSEQ + 65535; nbSeq > 0 -> os <> None /\ 0 < oa_cap o;
          seqs_ok os; rep_ok rep; fe = 0 \/ fe = 1;
          oa_cap o = 0 -> (pws_pred W |-- weak_valid_pointer dv);
          0 < oa_cap o -> layout_ok fs (oa_base o) (oa_N o) (oa_d o) (hc_ps h) (hc_ext h);
          hist_ptrs_ok fs o (hc_ext h);
          lit_pos l (oa_d o) (oa_cap o) bsm (Zlength lits); ext0_ok W fs (hc_ext h);
          dv = nullval /\ oa_cap o = 0 /\ lits = [];
          (* what the copies read is defined (memcpy and memmove are libc.c's byte loops): the history, the
             32 cells after the literals in the output array *)
          hist_def (oa_c o) (oa_d o) (hc_ps h) (hc_ext h); lit_slack_def l (oa_c o) (Zlength lits))
    PARAMS (p; dv; Vlong (Int64.repr (oa_cap o));
            offset_val (iw_off i) (iw_base i); Vlong (Int64.repr (Zlength (iw_s i)));
            Vint (Int.repr nbSeq); Vint (Int.repr 0))
    GLOBALS (gv)
    SEP (zstd_globals gv; pws_pred W; frame_fields p fs; tabs_seq gv p ox os fe; dent_of dent_def gv ox;
         field_at Ews t_dctx (DOT _entropy DOT _rep) (rep_vals rep) p;
         litfields p (oa_base o) (iw_base i) l lits lxb;
         data_at (oa_sh o) (tarray tuchar (oa_N o)) (oa_c o) (oa_base o);
         data_at (iw_sh i) (tarray tuchar (iw_N i)) (iw_c i) (iw_base i); ext_res (hc_ext h))
  POST [ tulong ]
    EX r: Z, EX oc': list val, EX rep': Z * Z * Z,
    PROP (0 <= r <= Int64.max_unsigned; Zlength oc' = oa_N o; rep_ok rep';
          unchanged_outside (oa_c o) oc' (oa_d o) (oa_d o + oa_cap o);
          is_error_code r = false ->
            r <= oa_cap o /\
            unchanged_outside (oa_c o) oc' (oa_d o) (oa_d o + Z.min (oa_cap o) (r + WILDCOPY_OVERLENGTH)) /\
            (hist_def (oa_c o) (oa_d o) (hc_ps h) (hc_ext h) ->
             (ext_clean (oa_d o) (oa_cap o) (hc_ext h) \/ (r <= bsm /\ ext_far (oa_d o) (oa_cap o) bsm (hc_ext h))) ->
               exists cnt, sublist (oa_d o) (oa_d o + r) oc' = zbytes cnt /\ bytes_ok cnt);
          oa_cap o = 0 \/
          (hist_view (oa_c o) (oa_d o) (hc_ps h) (hc_ext h) (hc_hist h) (hc_out h) (hc_wsize h) /\
           ext_clear (oa_d o) (hc_ps h) (oa_cap o) bsm (hc_ext h) (hc_hist h) (hc_out h) (hc_wsize h)) ->
          match seqs_model os (iw_s i) nbSeq rep (hc_hist h) (hc_out h) lits (hc_wsize h) with
          | Some (cnt, rep2) =>
              Zlength cnt <= bsm ->
              (is_error_code r = false /\ r = Zlength cnt /\ sublist (oa_d o) (oa_d o + r) oc' = zbytes cnt /\
               rep' = rep2) \/
              (is_error_code r = true /\ oa_cap o < Zlength cnt)
          | None => True
          end;
          is_error_code r = true -> dec_err r;
          byte_cells (oa_c o) -> byte_cells (iw_c i) -> ext_bytes (hc_ext h) -> byte_cells oc';
          seqs_exact os rep l lits lxb nbSeq o i h r oc' rep')
    RETURN (Vlong (Int64.repr r))
    SEP (zstd_globals gv; pws_pred W; frame_fields p fs;
         tabs_seq gv p ox os (if nbSeq =? 0 then fe else 1); dent_of dent_def gv ox;
         field_at Ews t_dctx (DOT _entropy DOT _rep) (rep_vals rep') p; lit_scratch_x p lxb;
         data_at (oa_sh o) (tarray tuchar (oa_N o)) oc' (oa_base o);
         data_at (iw_sh i) (tarray tuchar (iw_N i)) (iw_c i) (iw_base i); ext_res (hc_ext h)).

(* ---------- the join ---------- *)

(* the NULL case of seqs_spec's precondition *)
Definition seqs_null_case (x: globals * val * fstate * option ddx * option (fse_table * fse_table * fse_table) * Z *
    (Z * Z * Z) * litloc * list Z * list Z * Z * Z * list ptr_witness * outarr * inwin * hctx * val) : Prop :=
  let '(_, _, _, _, _, _, _, _, lits, _, _, _, _, o, _, _, dv) := x in dv = nullval /\ oa_cap o = 0 /\ lits = [].

(* the array specification gives the array case of seqs_spec: the same call with dst = base + d *)
Lemma seqs_sub_dst (allowed: litloc -> Prop) : funspec_sub (seqs_spec_arr allowed) (seqs_spec_dst allowed).
Proof.
  apply NDsubsume_subsume; [split; reflexivity |].
  split; [split; reflexivity |].
  intros [[[[[[[[[[[[[[[[gv p] fs] ox] os] fe] rep] l] lits] lxb] nbSeq] bsm] W] o] i] h] dv] [g args].
  Exists (gv, p, fs, ox, os, fe, rep, l, lits, lxb, nbSeq, bsm, W, o, i, h) emp.
  rewrite emp_sepcon. apply andp_right.
  - apply andp_left2. unfold PROPx, PARAMSx, GLOBALSx, SEPx. simpl. normalize.
    apply andp_right; [apply prop_right; tauto | apply derives_refl].
  - apply prop_right. intros rho'. rewrite emp_sepcon. apply andp_left2, derives_refl.
Qed.

(* seqs_spec from its two cases *)
Lemma seqs_join (allowed: litloc -> Prop) (f: function) (id: ident) :
  semax_body Vprog LOOP_GB f (id, seqs_spec_arr allowed) ->
  list_norepet (map fst (fn_params f) ++ map fst (fn_temps f)) ->
  semax_body Vprog LOOP_GB f (id, seqs_spec_null allowed) ->
  semax_body Vprog LOOP_GB f (id, seqs_spec allowed).
Proof.
  intros Ha Hl Hn.
  pose proof (seqs_sub_dst allowed) as Hs.
  unfold seqs_spec_null in Hn. unfold seqs_spec_dst in Hs. unfold seqs_spec.
  match type of Hn with semax_body _ _ _ (_, NDmk_funspec _ _ _ ?Pb _) =>
  match type of Hs with funspec_sub _ (NDmk_funspec _ _ _ ?Pa _) =>
    apply (semax_body_by_cases _ _ _ _ _ _ _ _ Pa Pb _ seqs_null_case _ Ha Hs Hl Hn) end end.
  - intros [[[[[[[[[[[[[[[[gv p] fs] ox] os] fe] rep] l] lits] lxb] nbSeq] bsm] W] o] i] h] dv] ga Hc.
    unfold seqs_null_case in Hc. cbv beta iota in Hc |- *. unfold PROPx. simpl.
    apply andp_derives; [| apply derives_refl]. apply prop_derives. tauto.
  - intros [[[[[[[[[[[[[[[[gv p] fs] ox] os] fe] rep] l] lits] lxb] nbSeq] bsm] W] o] i] h] dv] ga Hc.
    unfold seqs_null_case in Hc. cbv beta iota in Hc |- *. unfold PROPx. simpl.
    apply andp_derives; [| apply derives_refl]. apply prop_derives. tauto.
Qed.

(* ---------- the NULL case: the pure facts ---------- *)

(* no literals and capacity 0: the literals are not in dst (in the input or in litExtraBuffer) *)
Definition sn_out (l: litloc) : Prop := match l with LIn _ | LExtra => True | _ => False end.

Lemma sn_loc (l: litloc) (oc: list val) (d: Z) (i: inwin) : lits_at l oc d 0 i [] -> sn_out l.
Proof.
  unfold lits_at. rewrite Zlength_nil. intros (_ & _ & H).
  destruct l; simpl; auto; unfold WILDCOPY_OVERLENGTH, LITBUFFEREXTRASIZE in *; lia.
Qed.

(* the model of a section without sequences and literals: no content, the offsets kept *)
Lemma sn_model (os: option seq_tabs) (bits: list Z) (rep: Z * Z * Z) (hist out: list Z) (wsize bsm cap d: Z)
    (oc: list val) :
  match seqs_model os bits 0 rep hist out [] wsize with
  | Some (cnt, rep2) =>
      Zlength cnt <= bsm ->
      (is_error_code 0 = false /\ 0 = Zlength cnt /\ sublist d (d + 0) oc = zbytes cnt /\ rep = rep2) \/
      (is_error_code 0 = true /\ cap < Zlength cnt)
  | None => True
  end.
Proof.
  unfold seqs_model. simpl. rewrite app_nil_r, skipn_all. intros _. left.
  rewrite Z.add_0_r, sublist_nil. repeat split; reflexivity.
Qed.

(* the exact model: the last literals of none, nothing written, op unchanged *)
Lemma sn_exact (os: option seq_tabs) (rep: Z * Z * Z) (l: litloc) (lxb: list Z) (o: outarr) (i: inwin) (h: hctx) :
  oa_cap o = 0 -> sn_out l -> seqs_exact os rep l [] lxb 0 o i h 0 (oa_c o) rep.
Proof.
  intros Hcap Hl rb m body bo lr li lim sp ps ds de Hh Hrb Hdr Hm Hbo Hbn Hbs Hlr Hps Hds Hli Hlrd Hlrs.
  cbv zeta. unfold x_seq_section. cbn [Z.eqb].
  rewrite Zlength_nil in Hlr.
  assert (Hs: sp = false /\ lim = li /\ seq_oend l rb o = oa_d o - rb).
  { unfold seq_oend. rewrite Hcap. destruct l; simpl in Hl; try contradiction; simpl in Hlr;
      destruct Hlr as (_ & ? & ? & ?); repeat split; auto; lia. }
  destruct Hs as (-> & -> & Hoe).
  unfold x_last. cbn [xsp xmm xop xlr xli xlim xe_oend xe_src]. rewrite Hoe, Z.sub_diag.
  cbn. rewrite Z.add_0_r, Z.sub_diag. auto.
  change (0 >? 0) with false. cbv iota beta. rewrite Z.sub_diag. auto.
Qed.

(* ---------- the NULL case: the bodies ---------- *)

(* for (;;break) c; d  (a do { c } while (0) of the macros) *)
Lemma sn_dw0 {cs: compspecs} {Espec: OracleKind} (Delta: tycontext) (P Q: environ -> mpred) (c d: statement)
    (R: ret_assert) :
  semax Delta P c (loop1_ret_assert Q (overridePost Q R)) -> semax Delta Q d R ->
  semax Delta P (Ssequence (Sloop c Sbreak) d) R.
Proof.
  intros H1 H2. apply semax_seq with Q; [|exact H2].
  apply semax_loop with Q; [exact H1|].
  eapply semax_pre; [|apply semax_break]. destruct R; unfold loop2_ret_assert, overridePost; simpl.
  intros rho. apply andp_left2, derives_refl.
Qed.

(* the start of a NULL case: dst NULL, capacity 0, no literals, hence no sequences and the literals not in dst *)
Ltac sn_start :=
  match goal with Hn: _ = nullval /\ oa_cap _ = 0 /\ _ = [] |- _ =>
    let Hc := fresh "Hcap" in destruct Hn as (-> & Hc & ->) end;
  match goal with Hc: oa_cap _ = 0, Hl: lits_at _ _ _ _ _ [] |- _ =>
    rewrite Hc in Hl; pose proof (sn_loc _ _ _ _ Hl) end;
  match goal with Hr: 0 <= ?nb <= _, Hp: ?nb > 0 -> _ |- _ =>
    assert (nb = 0) by (destruct (Z.lt_ge_cases 0 nb); [destruct (Hp ltac:(lia)); lia | lia]);
    subst nb end.

(* the literal fields of no literals outside dst: litPtr = litBufferEnd = lp, a pointer (into the input array or
   litExtraBuffer), litSize 0, not_in_dst *)
Definition sn_lits (p lp: val) (lxb: list Z) : mpred :=
  field_at Ews t_dctx (DOT _litSize) (Vlong (Int64.repr 0)) p *
  field_at Ews t_dctx (DOT _litBufferLocation) (Vint (Int.repr 0)) p *
  lit_extra_at p lxb * field_at Ews t_dctx (DOT _litPtr) lp p *
  field_at Ews t_dctx (DOT _litBufferEnd) lp p * field_at_ Ews t_dctx (DOT _litBuffer) p.

Lemma sn_lits_intro (p ob ib: val) (l: litloc) (lxb: list Z) : sn_out l -> isptr ib ->
  litfields p ob ib l [] lxb |-- EX lp: val, !! isptr lp && sn_lits p lp lxb.
Proof.
  intros Hl Hib. unfold litfields, sn_lits. rewrite Zlength_nil.
  destruct l as [off| | |]; simpl in Hl; try contradiction; simpl loc_code; unfold LOC_NOT_IN_DST.
  - Exists (offset_val off ib). rewrite Z.add_0_r. entailer!.
  - Intros. unfold lit_extra_at. Intros.
    assert_PROP (field_compatible t_dctx (DOT _litExtraBuffer) p) as Hfc by entailer!.
    pose proof (field_address_isptr _ _ _ Hfc) as Hle. fold (lit_extra p) in Hle.
    Exists (lit_extra p). rewrite isptr_offset_val_zero by exact Hle.
    sep_apply (field_at_field_at_ Ews t_dctx (DOT _litBuffer)). entailer!.
Qed.

Lemma sn_lits_scratch (p lp: val) (lxb: list Z) : sn_lits p lp lxb |-- lit_scratch_x p lxb.
Proof.
  unfold sn_lits, lit_scratch_x.
  sep_apply (field_at_field_at_ Ews t_dctx (DOT _litSize)).
  sep_apply (field_at_field_at_ Ews t_dctx (DOT _litBufferLocation)).
  sep_apply (field_at_field_at_ Ews t_dctx (DOT _litPtr)).
  sep_apply (field_at_field_at_ Ews t_dctx (DOT _litBufferEnd)).
  cancel.
Qed.

(* the history pointers the bodies load are NULL or pointers *)
Lemma sn_hist_ptrs (fs: fstate) (o: outarr) (e: ext_seg) :
  hist_ptrs_ok fs o e -> isptr (oa_base o) -> match e with ExtSep _ eb _ _ _ _ => isptr eb | _ => True end ->
  is_pointer_or_null (fs_prefixStart fs) /\ is_pointer_or_null (fs_virtualStart fs) /\
  is_pointer_or_null (fs_dictEnd fs).
Proof.
  intros (Hq1 & Hq2 & Hq3) Hob Heb. split; [exact Hq1|]. split; [exact Hq2|].
  destruct Hq3 as [-> | [(k & _ & ->) | Hq3]]; [simpl; auto | destruct (oa_base o); try contradiction; exact I |].
  destruct e; try contradiction. destruct Hq3 as [-> _]. destruct eb; try contradiction; exact I.
Qed.

(* litEnd = litPtr + 0, lastLLSize = litEnd - litPtr = 0 *)
Lemma sn_add0 (q: val) : isptr q ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tulong q (Vlong (Int64.repr 0))) = q.
Proof.
  intros Hq. destruct q; try contradiction. simpl. unfold sem_add_ptr_long. simpl.
  rewrite Ptrofs.mul_zero. rewrite Ptrofs.add_zero. reflexivity.
Qed.

Lemma sn_sub0 {cs: compspecs} (q: val) : isptr q ->
  force_val (sem_binary_operation' Osub (tptr tuchar) (tptr tuchar) q q) = Vlong (Int64.repr 0).
Proof.
  intros Hq. rewrite <- (isptr_offset_val_zero q Hq). rewrite gd_sub by exact Hq. reflexivity.
Qed.

Lemma sn_sameblock (q: val) : isptr q -> is_true (sameblock q q).
Proof. intros Hq. rewrite <- (isptr_offset_val_zero q Hq). apply gd_sameblock; exact Hq. Qed.

(* the postcondition's pure part for r = 0, nothing written, the offsets kept *)
Lemma sn_post_pure (os: option seq_tabs) (rep: Z * Z * Z) (l: litloc) (lxb: list Z) (bsm: Z)
    (o: outarr) (i: inwin) (h: hctx) :
  outarr_ok o -> oa_cap o = 0 -> sn_out l ->
  Zlength (oa_c o) = oa_N o /\
  (is_error_code 0 = false ->
   0 <= oa_cap o /\
   unchanged_outside (oa_c o) (oa_c o) (oa_d o) (oa_d o + Z.min (oa_cap o) WILDCOPY_OVERLENGTH) /\
   (hist_def (oa_c o) (oa_d o) (hc_ps h) (hc_ext h) ->
    ext_clean (oa_d o) (oa_cap o) (hc_ext h) \/ 0 <= bsm /\ ext_far (oa_d o) (oa_cap o) bsm (hc_ext h) ->
    exists cnt : list Z, sublist (oa_d o) (oa_d o) (oa_c o) = zbytes cnt /\ bytes_ok cnt)) /\
  (oa_cap o = 0 \/
   hist_view (oa_c o) (oa_d o) (hc_ps h) (hc_ext h) (hc_hist h) (hc_out h) (hc_wsize h) /\
   ext_clear (oa_d o) (hc_ps h) (oa_cap o) bsm (hc_ext h) (hc_hist h) (hc_out h) (hc_wsize h) ->
   match seqs_model os (iw_s i) 0 rep (hc_hist h) (hc_out h) [] (hc_wsize h) with
   | Some (cnt, rep2) =>
       Zlength cnt <= bsm ->
       is_error_code 0 = false /\ 0 = Zlength cnt /\ sublist (oa_d o) (oa_d o) (oa_c o) = zbytes cnt /\
       rep = rep2 \/
       is_error_code 0 = true /\ oa_cap o < Zlength cnt
   | None => True
   end) /\
  (is_error_code 0 = true -> dec_err 0) /\
  seqs_exact os rep l [] lxb 0 o i h 0 (oa_c o) rep.
Proof.
  intros Ho Hcap Hl. destruct Ho as (_ & HN & _). split; [exact HN|].
  split.
  { intros _. rewrite Hcap. split; [lia|]. split; [intros k _ _; reflexivity|].
    intros _ _. exists []. rewrite sublist_nil. split; [reflexivity | constructor]. }
  split.
  { intros _. pose proof (sn_model os (iw_s i) rep (hc_hist h) (hc_out h) (hc_wsize h) bsm (oa_cap o) (oa_d o)
      (oa_c o)) as Hm. rewrite Z.add_0_r in Hm. exact Hm. }
  split; [intros E; vm_compute in E; discriminate E |].
  apply sn_exact; assumption.
Qed.

Lemma body_ZSTD_decompressSequences_bodySplitLitBuffer_null :
  semax_body Vprog LOOP_GB f_ZSTD_decompressSequences_bodySplitLitBuffer
    (_ZSTD_decompressSequences_bodySplitLitBuffer, seqs_spec_null is_split).
Proof.
  start_function. sn_start.
  (* the split literals have more than 65536 bytes: none here *)
  destruct l; unfold is_split, sn_out in *; contradiction.
Qed.

Lemma body_ZSTD_decompressSequences_body_null :
  semax_body Vprog LOOP_GB f_ZSTD_decompressSequences_body (_ZSTD_decompressSequences_body, seqs_spec_null not_split).
Proof.
  start_function. sn_start.
  match goal with Ho: sn_out _ |- _ => rename Ho into Hout end.
  assert_PROP (isptr (iw_base i)) as Hib by entailer!.
  assert_PROP (isptr (oa_base o)) as Hob by entailer!.
  assert_PROP (match hc_ext h with ExtSep _ eb _ _ _ _ => isptr eb | _ => True end) as Heb.
  { destruct (hc_ext h); unfold ext_res; entailer!. }
  match goal with Hh: hist_ptrs_ok _ _ _ |- _ => destruct (sn_hist_ptrs _ _ _ Hh Hob Heb) as (Hps & Hvs & Hde) end.
  sep_apply (sn_lits_intro p (oa_base o) (iw_base i) l lxb Hout Hib). Intros lp.
  unfold sn_lits, frame_fields. Intros. rewrite Hcap.
  forward. forward.
  forward_if (temp _t'1 nullval).
  { forward_call (nullval, 0). change (if 0 <? 0 then offset_val 0 nullval else nullval) with nullval.
    forward. entailer!. }
  { contradiction. }
  forward. forward. forward. forward. forward. forward. forward.
  rewrite (sn_add0 lp Plp).
  forward. forward. forward. forward. forward. forward.
  apply dec_skipbreak_seq.
  apply semax_if_seq. forward_if; [exfalso; match goal with Hz: Int.repr 0 <> Int.zero |- _ => apply Hz; reflexivity end |].
  forward. forward.
  { entailer!. apply prop_right, sn_sameblock, Plp. }
  rewrite (sn_sub0 lp Plp).
  apply -> seq_assoc. apply dec_skipbreak_seq. apply -> seq_assoc.
  match goal with |- semax _ ?P _ _ => apply sn_dw0 with (Q := P) end.
  - forward_if (temp _t'8 (Vlong (Int64.repr 0))).
    { forward. entailer!. }
    { contradiction. }
    forward_if.
    { discriminate. }
    { forward. entailer!. }
  - apply semax_if_seq. forward_if.
    { exfalso; congruence. }
    apply dec_skipbreak_seq. unfold MORE_COMMANDS, abbreviate.
    forward_if (temp _t'9 (Vlong (Int64.repr 0))).
    { forward. entailer!. }
    { exfalso; congruence. }
    forward.
    Exists 0 (oa_c o) rep. entailer!.
    + apply sn_post_pure; assumption.
    + change (0 =? 0) with true. cbv iota.
      eapply derives_trans; [| apply sepcon_derives; [apply derives_refl | apply (sn_lits_scratch p lp lxb)]].
      unfold sn_lits, frame_fields. cancel.
Qed.

Lemma body_ZSTD_decompressSequencesLong_body_null :
  semax_body Vprog LOOP_GB f_ZSTD_decompressSequencesLong_body
    (_ZSTD_decompressSequencesLong_body, seqs_spec_null (fun _ => True)).
Proof.
  start_function. sn_start.
  match goal with Ho: sn_out _ |- _ => rename Ho into Hout end.
  assert_PROP (isptr (iw_base i)) as Hib by entailer!.
  assert_PROP (isptr (oa_base o)) as Hob by entailer!.
  assert_PROP (match hc_ext h with ExtSep _ eb _ _ _ _ => isptr eb | _ => True end) as Heb.
  { destruct (hc_ext h); unfold ext_res; entailer!. }
  match goal with Hh: hist_ptrs_ok _ _ _ |- _ => destruct (sn_hist_ptrs _ _ _ Hh Hob Heb) as (Hps & Hvs & Hde) end.
  sep_apply (sn_lits_intro p (oa_base o) (iw_base i) l lxb Hout Hib). Intros lp.
  unfold sn_lits, frame_fields. Intros. rewrite Hcap.
  forward. forward.
  forward_if (temp _t'1 nullval).
  { discriminate. }
  { forward_call (nullval, 0). change (if 0 <? 0 then offset_val 0 nullval else nullval) with nullval.
    forward. entailer!. }
  forward. forward. forward. forward. forward. forward. forward. forward. forward. forward. forward.
  apply semax_if_seq. forward_if; [exfalso; match goal with Hz: Int.repr 0 <> Int.zero |- _ => apply Hz; reflexivity end |].
  forward. apply semax_if_seq. forward_if.
  { discriminate. }
  forward. forward.
  { entailer!. apply prop_right, sn_sameblock, Plp. }
  rewrite (sn_sub0 lp Plp).
  apply -> seq_assoc.
  match goal with |- semax _ ?P _ _ => apply sn_dw0 with (Q := P) end.
  - forward_if (temp _t'31 (Vlong (Int64.repr 0))).
    { forward. entailer!. }
    { contradiction. }
    forward_if.
    { discriminate. }
    { forward. entailer!. }
  - apply semax_if_seq. forward_if.
    { exfalso; congruence. }
    unfold MORE_COMMANDS, abbreviate.
    forward_if (temp _t'32 (Vlong (Int64.repr 0))).
    { forward. entailer!. }
    { exfalso; congruence. }
    forward.
    Exists 0 (oa_c o) rep. entailer!.
    + apply sn_post_pure; assumption.
    + change (0 =? 0) with true. cbv iota.
      eapply derives_trans; [| apply sepcon_derives; [apply derives_refl | apply (sn_lits_scratch p lp lxb)]].
      unfold sn_lits, frame_fields. cancel.
Qed.
