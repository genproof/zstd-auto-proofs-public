(* ZSTD_checkContinuity in ZSTD_decompressFrame's block loop (BLCont), C3: when the output starts a new segment
   the code compares previousDstEnd with prefixStart (pointer equality) and, when they differ, subtracts them.
   CompCert defines the comparison only on weakly valid pointers (or NULL against NULL), and the subtraction only
   in one block, so the call needs, besides bl_cont_ok's facts: the comparison's validity from the witness list
   [the output array; the dictionary's bytes; W], and prefixStart = NULL when previousDstEnd is NULL. *)
Require Import Zstd.proof.dec.v3.FS.BL.body.BLCont.
Local Open Scope logic.

Section CM_ContPre_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.

Lemma bl_cont_ps W md od osz0 ba fs hb v shk shd ob osz opos oc shs src c :
  bl_pre_ok W od osz0 ba shk shd ob osz opos oc shs src c -> bl_cinv md od osz0 ba fs hb v ->
  field_compatible (tarray tuchar osz) nil ob ->
  match od with
  | None => True
  | Some d => isptr (bd_eb d) -> field_compatible (tarray tuchar (Zlength (bd_b d))) nil (bd_eb d)
  end ->
  cont_moves fs (offset_val opos ob) (osz - opos) = true ->
  (pws_pred (pw_bytes shd osz oc ob :: bd_pw shk od :: W)
     |-- denote_tc_test_eq (fs_previousDstEnd fs) (fs_prefixStart fs)) /\
  (fs_previousDstEnd fs = nullval -> fs_prefixStart fs = nullval).
Proof.
  intros Hpre Hci Fob Fod Hm.
  destruct Hpre as (_ & Hh & Ho & _ & _ & Hbd & Hwd & _ & Hrk & Hp & _).
  destruct Hci as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwf & _ & Hl).
  rewrite Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_pws3.
  destruct (Zstd.proof.dec.v3.FS.BL.body.cont.ContPure.bc_fc_arr _ _ Fob ltac:(lia)) as (B & o & Eob & Hob).
  subst ob. unfold bl_hist_ok in Hh.
  destruct Hl as [(Hpe & Hps & Hvs & Hde & Hg & Hout) |
                  [(ob' & f0 & Eo & Hf0 & Hpe & Hps & Hvs & Hde & Hg) |
                   (ob' & f0 & pe & Eo & Hisp & Hf & Hpe0 & Hpe & Hps & Hvs & Hde & Hg)]].
  - (* no output yet: previousDstEnd and prefixStart are the dictionary's end and start (or both NULL) *)
    rewrite Hpe, Hps. destruct od as [d|].
    + destruct Hwf as [Hwf1 | (Hn & _ & Hds0 & _)].
      2:{ simpl bd_end; simpl bd_start. rewrite Hn. cbn [bd_off].
          split; [apply Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_teq_nn | auto]. }
      pose proof Hwf1 as (Hds & _ & _ & Heb & _).
      assert (Hr: bd_res shk (Some d) = data_at shk (tarray tuchar (Zlength (bd_b d))) (zbytes (bd_b d)) (bd_eb d))
        by (apply bytes_at_ptr; exact Heb).
      pose proof (Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_dict_end_wvp W d shk shd _ _
                    (or_introl Hwf1) Hrk Hbd) as Hend.
      simpl bd_end in Hend |- *; simpl bd_start.
      destruct (bd_eb d) as [| | | | | b0 i0] eqn:Eb; try contradiction.
      cbn [bd_off] in Hend |- *.
      split; [| intros E; discriminate E].
      destruct (Z.eq_dec (Zlength (bd_b d)) 0) as [H0 | H0].
      * assert (Hd0: bd_ds0 d = 0) by lia. rewrite H0 in Hend |- *. rewrite Hd0.
        apply Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_teq_same; [exact I |].
        apply sepcon_weak_valid_pointer2. exact Hend.
      * apply Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_teq_sb.
        { simpl. unfold sameblock. destruct (peq b0 b0); auto. }
        { apply sepcon_weak_valid_pointer2. exact Hend. }
        { apply sepcon_weak_valid_pointer2, sepcon_weak_valid_pointer1. rewrite Hr.
          apply Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_arr_wvp.
          - apply readable_nonidentity; auto.
          - lia.
          - pose proof (Zlength_nonneg (bd_b d)). lia. }
    + simpl. split; [apply Zstd.proof.dec.v3.FS.BL.body.cont.ContSep.bc_teq_nn | auto].
  - (* stuck at the capacity's end: the output has no room, ZSTD_checkContinuity does not move *)
    exfalso. rewrite Eo in Hh. destruct Hh as (E1 & E2 & _ & _). subst ob' f0.
    assert (osz = osz0) by (apply Ho; congruence). subst osz0.
    replace (osz - opos) with 0 in Hm by lia. discriminate Hm.
  - (* moved to this output, continuing it: no new segment *)
    exfalso. rewrite Eo in Hh. destruct Hh as (E1 & E2 & _ & _). subst ob' pe.
    unfold cont_moves in Hm.
    rewrite Hg, Hpe, !Zstd.proof.dec.v3.FS.BL.body.cont.ContPure.bc_veqb_refl in Hm. simpl in Hm.
    rewrite andb_false_r in Hm. discriminate Hm.
Qed.

End CM_ContPre_1.
