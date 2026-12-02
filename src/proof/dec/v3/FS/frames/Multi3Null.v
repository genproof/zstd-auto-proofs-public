(* FS3 one-shot frames, ZSTD_decompressMultiFrame on C3: the output dst may be NULL (with capacity 0).

   C3 has no ZSTD_emptyBuffer (the previous code's F9): an empty dst given as NULL stays NULL and is passed to
   ZSTD_checkContinuity and ZSTD_decompressFrame (whose specification takes the output as an mbuf and dst as
   optr).  This file gives the loop's output as Spec_api6.mbuf: the frame's output array (mf_oaN) and the witness
   lists of the calls (wdst, wpre, wcontN) are the previous ones (Multi3Pre) for an array, and the empty output at
   NULL otherwise; and the premises of ZSTD_checkContinuity (C3's statement: previousDstEnd is compared with
   prefixStart) and of ZSTD_decompressFrame in both cases. *)
Require Export Zstd.proof.dec.v3.FS.frames.Multi3Pre.
Local Open Scope logic.

Section CM_Multi3Null_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.

(* ---------- mbuf ---------- *)

Lemma mbuf_ptr: forall sh n c p, isptr p -> mbuf sh n c p = data_at sh (tarray tuchar n) c p.
Proof. intros sh n c p Hp. unfold mbuf. rewrite if_false; auto. intros ->. exact Hp. Qed.

Lemma mbuf_nul: forall sh n c, mbuf sh n c nullval = !! (n = 0 /\ c = []) && emp.
Proof. intros. unfold mbuf. rewrite if_true; auto. Qed.

Lemma mbuf_facts: forall sh n c p, 0 <= n ->
  mbuf sh n c p |-- !! ((p = nullval /\ n = 0 /\ c = []) \/ (field_compatible (tarray tuchar n) [] p /\ Zlength c = n)).
Proof.
  intros sh n c p Hn. unfold mbuf. destruct (eq_dec p nullval) as [E | E].
  - Intros. apply prop_right. left. tauto.
  - entailer!; right; split; auto.
Qed.

(* the buffer facts the loop keeps: NULL with no cells, or an array *)
Definition out_ok (cap: Z) (oc: list val) (dst: val) : Prop :=
  (dst = nullval /\ cap = 0 /\ oc = []) \/ (field_compatible (tarray tuchar cap) [] dst /\ Zlength oc = cap).

Lemma out_ok_len: forall cap oc dst, out_ok cap oc dst -> Zlength oc = cap.
Proof. intros cap oc dst [(_ & -> & ->) | (_ & H)]; auto. Qed.

Lemma out_ok_ptr: forall cap oc dst, out_ok cap oc dst -> dst <> nullval -> isptr dst.
Proof. intros cap oc dst [(E & _) | ((H & _) & _)] N; [contradiction | exact H]. Qed.

(* ---------- the witness of the whole output (ZSTD_decompressBegin_usingDict) ---------- *)

Definition wdst (W: list ptr_witness) (shd: share) (cap: Z) (oc: list val) (dst: val) : list ptr_witness :=
  if eq_dec dst nullval then W else W ++ [pw_bytes shd cap oc dst].

Lemma wdst_fold: forall W shd cap oc dst,
  pws_pred W * mbuf shd cap oc dst |-- pws_pred (wdst W shd cap oc dst).
Proof.
  intros. unfold wdst, mbuf. destruct (eq_dec dst nullval).
  - Intros. rewrite sepcon_emp. apply derives_refl.
  - apply pws_fold1.
Qed.

Lemma wdst_unfold: forall W shd cap oc dst, out_ok cap oc dst ->
  pws_pred (wdst W shd cap oc dst) |-- pws_pred W * mbuf shd cap oc dst.
Proof.
  intros W shd cap oc dst Ho. unfold wdst, mbuf. destruct (eq_dec dst nullval) as [E | E].
  - destruct Ho as [(_ & -> & ->) | ((Hp & _) & _)]; [| subst; contradiction].
    entailer!.
  - apply pws_unfold1.
Qed.

(* the caller's dictionary bytes for ZSTD_decompressBegin_usingDict: buf_ok with the output as a witness, or, for
   a NULL output, an empty dictionary at a valid pointer (dict_ptr_ok_any's only case there) *)
Lemma dict_buf_ok_extN: forall W sh n pk shd cap dst oc,
  dict_ptr_ok_any W sh n pk shd cap dst -> Zlength oc = cap ->
  buf_ok (wdst W shd cap oc dst) sh n pk.
Proof.
  intros W sh n pk shd cap dst oc Hd Hoc. unfold wdst. destruct (eq_dec dst nullval) as [E | E].
  2: apply dict_buf_ok_ext_any; auto.
  subst dst. destruct Hd as [[(Hs & _) | (-> & Hv & _)] | (Hs & _)];
    try (destruct pk; discriminate Hs).
  unfold buf_ok. assert_PROP (isptr pk) as Hp by (unfold data_at_; entailer!).
  rewrite isptr_offset_val_zero by auto.
  assert (H1: pws_pred W * data_at_ sh (tarray tuchar 0) pk |-- valid_pointer pk).
  { eapply derives_trans; [apply sepcon_derives; [exact Hv | apply derives_refl] |]. apply extend_valid_pointer. }
  apply andp_right; (eapply derives_trans; [exact H1 | apply valid_pointer_weak]).
Qed.

(* ---------- ZSTD_checkContinuity ---------- *)

(* the witnesses of ZSTD_checkContinuity: the output and the dictionary's extDict (nothing for a NULL output, which
   ZSTD_checkContinuity, called with capacity 0, does not compare) *)
Definition wcontN (W: list ptr_witness) (shd: share) (cap: Z) (oc: list val) (dst: val) (a: darg) (dm: dict_model) :=
  if eq_dec dst nullval then W else wcont W shd cap oc dst a dm.

Lemma wcontN_fold: forall W shd cap oc dst a dm, out_ok cap oc dst ->
  pws_pred W * mbuf shd cap oc dst * ext_res (ext_of a dm) |--
  pws_pred (wcontN W shd cap oc dst a dm) * (if eq_dec dst nullval then ext_res (ext_of a dm) else emp).
Proof.
  intros W shd cap oc dst a dm Ho. unfold wcontN, mbuf. destruct (eq_dec dst nullval) as [E | E].
  - Intros. rewrite sepcon_emp. apply derives_refl.
  - rewrite sepcon_emp. apply wcont_fold.
Qed.

Lemma wcontN_unfold: forall W shd cap oc dst a dm, out_ok cap oc dst ->
  pws_pred (wcontN W shd cap oc dst a dm) * (if eq_dec dst nullval then ext_res (ext_of a dm) else emp) |--
  pws_pred W * mbuf shd cap oc dst * ext_res (ext_of a dm).
Proof.
  intros W shd cap oc dst a dm Ho. unfold wcontN, mbuf. destruct (eq_dec dst nullval) as [E | E].
  - destruct Ho as [(_ & -> & ->) | ((Hp & _) & _)]; [| subst; contradiction]. entailer!.
  - rewrite sepcon_emp. apply wcont_unfold.
Qed.

Lemma cont_moves_0: forall fs d, cont_moves fs d 0 = false.
Proof. intros. reflexivity. Qed.

Lemma continuity_0: forall fs d, continuity fs d 0 = fs.
Proof. intros. reflexivity. Qed.

Transparent denote_tc_test_eq.
Lemma test_eq_weak2: forall P x y, sameblock x y = true ->
  P |-- weak_valid_pointer x -> P |-- weak_valid_pointer y -> P |-- denote_tc_test_eq x y.
Proof.
  intros P x y Hs Hx Hy. destruct x; try discriminate; destruct y; try discriminate.
  unfold denote_tc_test_eq, test_eq_ptrs. rewrite Hs. apply andp_right; auto.
Qed.

Lemma test_eq_nn: forall P, P |-- denote_tc_test_eq nullval nullval.
Proof. intros. unfold denote_tc_test_eq, nullval. simpl. apply andp_right; apply prop_right; auto. Qed.
Opaque denote_tc_test_eq.

Lemma data_at_wv_off: forall sh n c p i, readable_share sh -> 0 <= i <= n -> 0 < n ->
  data_at sh (tarray tuchar n) c p |-- weak_valid_pointer (offset_val i p).
Proof.
  intros. sep_apply (data_at_memory_block sh (tarray tuchar n) c p).
  simpl sizeof. rewrite Z.max_r by lia. rewrite Z.mul_1_l.
  apply memory_block_weak_valid_pointer; [lia | lia | apply readable_nonidentity; auto].
Qed.

(* C3's ZSTD_checkContinuity compares previousDstEnd with prefixStart when the output moves: after Begin they are
   both NULL (no dictionary) or the two ends of the dictionary's bytes *)
Lemma cont_pde_ps: forall W shd cap oc dst a fs1 cold dm f,
  darg_ok3 W a shd cap dst -> darg_wf a -> darg_c a dm -> Zlength oc = cap ->
  let fsB := fs_after_begin a fs1 cold dm f in
  (pws_pred (wcont W shd cap oc dst a dm) |-- denote_tc_test_eq (fs_previousDstEnd fsB) (fs_prefixStart fsB)) /\
  (fs_previousDstEnd fsB = nullval -> fs_prefixStart fsB = nullval).
Proof.
  intros W shd cap oc dst a fs1 cold dm f Hok Hwf Hm Hoc fsB. subst fsB.
  rewrite wcont_split.
  destruct a as [| sh pk b | x buf sh]; simpl.
  - split; [apply test_eq_nn | auto].
  - destruct (Zlength b =? 0) eqn:Eb; simpl; [split; [apply test_eq_nn | auto] |].
    apply Z.eqb_neq in Eb.
    pose proof Hwf as (Hsh & _ & _ & Hpk & bk & o & -> & Ho).
    destruct Hm as (ores & _ & Hm). rewrite (proj2 (Z.eqb_neq _ _) Eb) in Hm.
    destruct (dict_auto_c_suffix _ _ _ Hm) as [pre Hpre].
    assert (Hle: Zlength (dm_content dm) <= Zlength b)
      by (rewrite Hpre, Zlength_app; pose proof (Zlength_nonneg pre); lia).
    pose proof (Zlength_nonneg (dm_content dm)). pose proof (Zlength_nonneg b).
    split; [| intros E; discriminate E].
    apply test_eq_weak2.
    + simpl. destruct (peq bk bk); [reflexivity | congruence].
    + apply sepcon_weak_valid_pointer2. apply data_at_wv_off; auto; lia.
    + apply sepcon_weak_valid_pointer2. apply data_at_wv_off; auto; lia.
  - destruct Hwf as (_ & _ & _ & _ & Hrs & Hcp & [(bk & o & Hbuf & _) | (Hbuf & Hr & Hn0)]); subst buf.
    2:{ simpl. split; [apply test_eq_nn | auto]. }
    rewrite (ddx_end_ptr x (Vptr bk o)) by exact I.
    split; [| intros E; discriminate E].
    pose proof (Zlength_nonneg (dx_bytes x)) as Hn.
    destruct (Z.eq_dec (Zlength (dx_bytes x)) 0) as [Z0 | Z0].
    + rewrite Z0. rewrite isptr_offset_val_zero by exact I.
      (* an empty extDict: its pointer is weakly valid by the witnesses (ext0_ok's argument) *)
      destruct (ddx_copied x) eqn:Ec; [specialize (Hcp eq_refl); lia |].
      destruct (Hok Ec ltac:(discriminate)) as [_ Hd]. rewrite Z0 in Hd.
      assert (Hw: pws_pred W |-- weak_valid_pointer (Vptr bk o)).
      { destruct Hd as [[(_ & _ & Hb) | (_ & Hv & _)] | (_ & _ & Hv)].
        - unfold buf_ok in Hb. eapply derives_trans; [| eapply derives_trans; [exact Hb | apply andp_left1, derives_refl]].
          rewrite <- (sepcon_emp (pws_pred W)) at 1.
          apply sepcon_derives; [apply derives_refl |]. unfold data_at_. apply data_at_zero_array; auto; try exact I.
        - eapply derives_trans; [exact Hv | apply valid_pointer_weak].
        - eapply derives_trans; [exact Hv | apply valid_pointer_weak]. }
      apply test_eq_weak2; [simpl; destruct (peq bk bk); [reflexivity | congruence] | |];
        do 2 apply sepcon_weak_valid_pointer1; exact Hw.
    + apply test_eq_weak2.
      * simpl. destruct (peq bk bk); [reflexivity | congruence].
      * apply sepcon_weak_valid_pointer2. destruct (ddx_copied x) eqn:Ec.
        -- apply data_at_wv_off; [apply writable_readable, writable_Ews | lia | lia].
        -- apply data_at_wv_off; [apply Hrs; auto; discriminate | lia | lia].
      * apply sepcon_weak_valid_pointer2.
        rewrite <- (isptr_offset_val_zero (Vptr bk o)) at 2 by exact I.
        destruct (ddx_copied x) eqn:Ec.
        -- apply data_at_wv_off; [apply writable_readable, writable_Ews | lia | lia].
        -- apply data_at_wv_off; [apply Hrs; auto; discriminate | lia | lia].
Qed.

(* the premises of C3's ZSTD_checkContinuity at the output position optr u dst, with capacity cap - u *)
Lemma cont_pre3: forall W shd cap oc dst a fs1 cold dm f u,
  darg_ok3 W a shd cap dst -> darg_wf a -> darg_c a dm -> out_ok cap oc dst -> readable_share shd -> 0 <= u <= cap ->
  let fsB := fs_after_begin a fs1 cold dm f in
  (0 < cap - u -> fs_gpDictCopy fsB = Vint (Int.repr 0) ->
     pws_pred (wcontN W shd cap oc dst a dm) |-- denote_tc_test_eq (optr u dst) (fs_previousDstEnd fsB)) /\
  (cont_moves fsB (optr u dst) (cap - u) = true ->
     isptr (optr u dst) /\
     (pws_pred (wcontN W shd cap oc dst a dm) |-- denote_tc_test_eq (fs_previousDstEnd fsB) (fs_prefixStart fsB)) /\
     (fs_previousDstEnd fsB <> nullval -> sameblock (fs_previousDstEnd fsB) (fs_prefixStart fsB) = true) /\
     (fs_previousDstEnd fsB = nullval -> fs_prefixStart fsB = nullval)).
Proof.
  intros W shd cap oc dst a fs1 cold dm f u Hok Hwf Hm Ho Hsh Hu fsB. subst fsB.
  destruct Ho as [(-> & -> & ->) | (Hfc & Hoc)].
  { assert (u = 0) by lia. subst u. rewrite Z.sub_0_r.
    split; [intros; lia | intros E; rewrite cont_moves_0 in E; discriminate]. }
  assert (Hd: isptr dst) by (destruct Hfc; auto).
  unfold wcontN. rewrite if_false by (intros E; subst; contradiction).
  rewrite optr_ptr by exact Hd.
  destruct (cont_pre W shd cap oc dst a fs1 cold dm f u Hok Hwf Hm Hoc Hfc Hsh Hu) as [H1 H2].
  destruct (cont_pde_ps W shd cap oc dst a fs1 cold dm f Hok Hwf Hm Hoc) as [P1 P2].
  split; [exact H1 |]. intros Hc. destruct (H2 Hc) as (Q1 & _ & Q3). auto.
Qed.

(* ---------- ZSTD_decompressFrame ---------- *)

(* the frame's output array: as before for an array, the empty output at NULL *)
Definition mf_oaN (a: darg) (shd: share) (cap: Z) (oc: list val) (dst: val) (u: Z) : outarr :=
  if eq_dec dst nullval then Build_outarr shd nullval 0 [] 0 0 else mf_oa a shd cap oc dst u.

(* the frame's witnesses: the bytes written so far *)
Definition wpre (W: list ptr_witness) (shd: share) (u: Z) (oc: list val) (dst: val) : list ptr_witness :=
  if eq_dec dst nullval then W else W ++ [pw_bytes shd u (sublist 0 u oc) dst].

Lemma mf_e_null: forall a dm cap u, cap = 0 -> mf_e a dm nullval cap u = ext_of a dm.
Proof.
  intros a dm cap u ->. unfold mf_e, gap0. destruct a; try reflexivity.
  rewrite !andb_false_r. reflexivity.
Qed.

Lemma mf_back_null: forall a cap u oc', cap = 0 -> mf_back a nullval cap u oc' = oc'.
Proof.
  intros a cap u oc' ->. unfold mf_back, gap0. destruct a; try reflexivity.
  rewrite !andb_false_r. reflexivity.
Qed.

Lemma mf_oa_base_ptr: forall a shd cap oc dst u, isptr dst -> isptr (oa_base (mf_oa a shd cap oc dst u)).
Proof.
  intros a shd cap oc dst u Hd. unfold mf_oa. destruct (gap0 a dst cap u) eqn:G.
  - destruct (gap0_elim _ _ _ _ G) as (sh & pk & b & -> & _ & _ & _ & E). cbn [oa_base].
    destruct pk; try (subst dst; contradiction). exact I.
  - cbn [oa_base]. destruct dst; try contradiction. exact I.
Qed.

Lemma mf_oaN_dst: forall a shd cap oc dst u, out_ok cap oc dst -> 0 <= u <= cap ->
  optr (oa_d (mf_oaN a shd cap oc dst u)) (oa_base (mf_oaN a shd cap oc dst u)) = optr u dst /\
  oa_cap (mf_oaN a shd cap oc dst u) = cap - u.
Proof.
  intros a shd cap oc dst u Ho Hu. unfold mf_oaN. destruct (eq_dec dst nullval) as [E | E].
  - subst dst. destruct Ho as [(_ & -> & _) | ((Hp & _) & _)]; [| contradiction].
    cbn [oa_d oa_base oa_cap]. rewrite !optr_null. split; [reflexivity | lia].
  - assert (Hd: isptr dst) by (eapply out_ok_ptr; eauto).
    destruct (mf_oa_dst a shd cap oc dst u Hd) as [E1 E2].
    rewrite (optr_ptr _ _ (mf_oa_base_ptr a shd cap oc dst u Hd)), (optr_ptr _ _ Hd). auto.
Qed.

Lemma mf_oaN_ok: forall W a shd cap oc dst u,
  darg_ok3 W a shd cap dst -> darg_wf a -> writable_share shd -> out_ok cap oc dst -> 0 <= u <= cap ->
  cap <= 2 ^ 63 - 1 -> outarr_ok (mf_oaN a shd cap oc dst u).
Proof.
  intros W a shd cap oc dst u Hok Hwf Hsh Ho Hu Hc. unfold mf_oaN. destruct (eq_dec dst nullval) as [E | E].
  - unfold outarr_ok. cbn [oa_sh oa_c oa_N oa_d oa_cap]. split; [exact Hsh |]. rewrite Zlength_nil. lia.
  - eapply mf_oa_ok; eauto. eapply out_ok_len; eauto.
Qed.

Lemma mf_wvN: forall W shd cap oc dst a u, buf_ok W shd cap dst -> 0 <= u <= cap ->
  writable_share shd -> out_ok cap oc dst ->
  oa_cap (mf_oaN a shd cap oc dst u) = 0 ->
  pws_pred (wpre W shd u oc dst) |--
    weak_valid_pointer (optr (oa_d (mf_oaN a shd cap oc dst u)) (oa_base (mf_oaN a shd cap oc dst u))).
Proof.
  intros W shd cap oc dst a u Hb Hu Hsh Ho Hz. unfold mf_oaN, wpre in *. destruct (eq_dec dst nullval) as [E | E].
  - cbn [oa_d oa_base]. rewrite optr_null. eapply derives_trans; [apply valid_pointer_null | apply valid_pointer_weak].
  - destruct Ho as [(? & _) | (Hfc & Hoc)]; [contradiction |].
    assert (Hd: isptr dst) by (destruct Hfc; auto).
    rewrite (optr_ptr _ _ (mf_oa_base_ptr a shd cap oc dst u Hd)). apply mf_wv; auto.
Qed.

Lemma hist_ptrs_mfN: forall a fs1 cold dm f dst cap oc u, darg_wf a -> out_ok cap oc dst -> 0 <= u <= cap ->
  hist_ptrs_e (continuity (fs_after_begin a fs1 cold dm f) (optr u dst) (cap - u)) (mf_e a dm dst cap u).
Proof.
  intros a fs1 cold dm f dst cap oc u Hwf Ho Hu. destruct Ho as [(-> & -> & ->) | ((Hd & _) & _)].
  - assert (u = 0) by lia. subst u. rewrite mf_e_null by reflexivity. rewrite Z.sub_0_r, continuity_0.
    rewrite <- (continuity_0 _ (Vptr xH Ptrofs.zero)). apply hist_ptrs_after; auto. exact I.
  - rewrite optr_ptr by exact Hd. apply hist_ptrs_mf; auto.
Qed.

(* ext0_after without a witness more *)
Lemma ext0_after_W: forall W shd cap dst a fs1 cold dm f d n,
  darg_ok3 W a shd cap dst -> darg_wf a ->
  ext0_ok W (continuity (fs_after_begin a fs1 cold dm f) d n) (ext_of a dm).
Proof.
  intros W shd cap dst a fs1 cold dm f d n Hok Hwf.
  destruct a as [| sh pk b | x buf sh]; simpl; auto.
  - destruct (Zlength b =? 0) eqn:E; simpl; auto. intros H0. apply Z.eqb_neq in E. contradiction.
  - destruct Hwf as (_ & _ & _ & _ & _ & Hcp & [(bk & o & Ebuf & _) | (-> & Hr & _)]);
      [| unfold ddx_copied; rewrite Hr; simpl; auto].
    subst buf. cbv beta iota. set (buf := Vptr bk o).
    intros H0.
    assert (Ed: fs_dictEnd (continuity (fs_after_begin (DA_ddict x buf sh) fs1 cold dm f) d n) = ddx_end x buf)
      by (unfold continuity; destruct (cont_moves _ d n); reflexivity).
    cbn [fs_after_begin] in Ed. rewrite Ed. rewrite (ddx_end_ptr x buf) by exact I. rewrite H0.
    assert (Hbp: isptr buf) by exact I.
    rewrite isptr_offset_val_zero by auto.
    destruct (ddx_copied x) eqn:Ec; [specialize (Hcp eq_refl); rewrite H0 in Hcp; lia |].
    destruct (Hok Ec ltac:(unfold buf; discriminate)) as [_ Hd]. rewrite H0 in Hd.
    destruct Hd as [[(_ & _ & Hb) | (_ & Hv & _)] | (_ & _ & Hv)].
    + unfold buf_ok in Hb. eapply derives_trans; [| apply andp_left1, derives_refl].
      eapply derives_trans; [| exact Hb]. rewrite <- (sepcon_emp (pws_pred W)) at 1.
      apply sepcon_derives; [apply derives_refl |]. unfold data_at_. apply data_at_zero_array; auto; try exact I.
    + eapply derives_trans; [exact Hv | apply valid_pointer_weak].
    + eapply derives_trans; [exact Hv | apply valid_pointer_weak].
Qed.

Lemma ext0_mfN: forall W shd cap oc dst a fs1 cold dm f u,
  darg_ok3 W a shd cap dst -> darg_wf a -> out_ok cap oc dst ->
  ext0_ok (wpre W shd u oc dst) (continuity (fs_after_begin a fs1 cold dm f) (optr u dst) (cap - u))
    (mf_e a dm dst cap u).
Proof.
  intros W shd cap oc dst a fs1 cold dm f u Hok Hwf Ho. unfold wpre.
  destruct (eq_dec dst nullval) as [E | E].
  - subst dst. destruct Ho as [(_ & -> & _) | ((Hp & _) & _)]; [| contradiction].
    rewrite mf_e_null by reflexivity. eapply ext0_after_W; eauto.
  - eapply ext0_mf; eauto.
Qed.

Lemma cont_layout_anyN: forall W shd cap oc dst a fs1 cold dm f u,
  darg_ok3 W a shd cap dst -> darg_wf a -> darg_c a dm -> out_ok cap oc dst -> 0 <= u <= cap ->
  0 < oa_cap (mf_oaN a shd cap oc dst u) ->
  frame_hist (continuity (fs_after_begin a fs1 cold dm f) (optr u dst) (cap - u))
    (oa_base (mf_oaN a shd cap oc dst u)) (oa_N (mf_oaN a shd cap oc dst u)) (oa_c (mf_oaN a shd cap oc dst u))
    (oa_d (mf_oaN a shd cap oc dst u)) (mf_e a dm dst cap u) (dm_content dm).
Proof.
  intros W shd cap oc dst a fs1 cold dm f u Hok Hwf Hm Ho Hu Hp.
  destruct (mf_oaN_dst a shd cap oc dst u Ho Hu) as [_ Ec]. rewrite Ec in Hp.
  destruct Ho as [(-> & -> & _) | (Hfc & Hoc)]; [lia |].
  assert (Hd: isptr dst) by (destruct Hfc; auto).
  unfold mf_oaN. rewrite if_false by (intros E; subst; contradiction).
  rewrite optr_ptr by exact Hd. eapply cont_layout_any; eauto; lia.
Qed.

(* the resources around ZSTD_decompressFrame *)
Lemma mf_pre_sepN: forall W shd cap (oc: list val) dst a dm u,
  darg_ok3 W a shd cap dst -> darg_wf a -> out_ok cap oc dst -> 0 <= u <= cap ->
  pws_pred W * mbuf shd cap oc dst * ext_res (ext_of a dm) |--
  pws_pred (wpre W shd u oc dst) *
  mbuf (oa_sh (mf_oaN a shd cap oc dst u)) (oa_N (mf_oaN a shd cap oc dst u))
    (oa_c (mf_oaN a shd cap oc dst u)) (oa_base (mf_oaN a shd cap oc dst u)) * ext_res (mf_e a dm dst cap u).
Proof.
  intros W shd cap oc dst a dm u Hok Hwf Ho Hu. unfold mf_oaN, wpre.
  destruct (eq_dec dst nullval) as [E | E].
  - subst dst. destruct Ho as [(_ & -> & ->) | ((Hp & _) & _)]; [| contradiction].
    rewrite mf_e_null by reflexivity. cbn [oa_sh oa_N oa_c oa_base]. rewrite !mbuf_nul. entailer!.
  - destruct Ho as [(? & _) | (Hfc & Hoc)]; [contradiction |].
    assert (Hd: isptr dst) by (destruct Hfc; auto).
    rewrite (mbuf_ptr _ _ _ _ Hd), (mbuf_ptr _ _ _ _ (mf_oa_base_ptr a shd cap oc dst u Hd)).
    rewrite (split_out shd cap oc dst u) by auto.
    sep_apply (pws_fold1 W shd u (sublist 0 u oc) dst).
    sep_apply (mf_pre_sep W shd cap oc dst a dm u Hok Hwf Hoc Hfc Hu). cancel.
Qed.

Lemma mf_post_sepN: forall W shd cap (oc: list val) dst a dm u (oc': list val),
  darg_ok3 W a shd cap dst -> darg_wf a -> out_ok cap oc dst -> 0 <= u <= cap ->
  Zlength oc' = oa_N (mf_oaN a shd cap oc dst u) ->
  unchanged_outside (oa_c (mf_oaN a shd cap oc dst u)) oc' (oa_d (mf_oaN a shd cap oc dst u))
    (oa_d (mf_oaN a shd cap oc dst u) + oa_cap (mf_oaN a shd cap oc dst u)) ->
  pws_pred (wpre W shd u oc dst) *
  mbuf (oa_sh (mf_oaN a shd cap oc dst u)) (oa_N (mf_oaN a shd cap oc dst u)) oc'
    (oa_base (mf_oaN a shd cap oc dst u)) * ext_res (mf_e a dm dst cap u) |--
  pws_pred W * mbuf shd cap (sublist 0 u oc ++ mf_back a dst cap u oc') dst * ext_res (ext_of a dm).
Proof.
  intros W shd cap oc dst a dm u oc' Hok Hwf Ho Hu Hl Hun. unfold mf_oaN, wpre in *.
  destruct (eq_dec dst nullval) as [E | E].
  - subst dst. destruct Ho as [(_ & -> & ->) | ((Hp & _) & _)]; [| contradiction].
    cbn [oa_sh oa_N oa_base] in *. rewrite mf_e_null, mf_back_null by reflexivity.
    apply Zlength_nil_inv in Hl. subst oc'. assert (u = 0) by lia. subst u.
    rewrite !mbuf_nul. entailer!.
  - destruct Ho as [(? & _) | (Hfc & Hoc)]; [contradiction |].
    assert (Hd: isptr dst) by (destruct Hfc; auto).
    rewrite (mbuf_ptr _ _ _ _ Hd), (mbuf_ptr _ _ _ _ (mf_oa_base_ptr a shd cap oc dst u Hd)).
    sep_apply (mf_post_sep W shd cap oc dst a dm u oc' Hok Hwf Hoc Hfc Hu Hl Hun).
    sep_apply (pws_unfold1 W shd u (sublist 0 u oc) dst).
    destruct (mf_back_facts a shd cap oc dst u oc' Hu Hoc Hl) as [Hlb _].
    rewrite <- (merge_out shd cap oc (mf_back a dst cap u oc') dst u) by auto. cancel.
Qed.

Lemma mf_back_factsN: forall a shd cap oc dst u oc', 0 <= u <= cap -> out_ok cap oc dst ->
  Zlength oc' = oa_N (mf_oaN a shd cap oc dst u) ->
  Zlength (mf_back a dst cap u oc') = cap - u /\
  forall r, 0 <= r <= cap - u ->
    sublist (oa_d (mf_oaN a shd cap oc dst u)) (oa_d (mf_oaN a shd cap oc dst u) + r) oc' =
    sublist 0 r (mf_back a dst cap u oc').
Proof.
  intros a shd cap oc dst u oc' Hu Ho Hl. unfold mf_oaN in *. destruct (eq_dec dst nullval) as [E | E].
  - subst dst. destruct Ho as [(_ & -> & _) | ((Hp & _) & _)]; [| contradiction].
    rewrite mf_back_null by reflexivity. cbn [oa_N oa_d] in *. split; [lia | intros; reflexivity].
  - apply mf_back_facts; auto. eapply out_ok_len; eauto.
Qed.

(* the output after a frame *)
Lemma out_ok_step: forall cap oc dst u oc', out_ok cap oc dst -> 0 <= u <= cap -> Zlength oc' = cap - u ->
  out_ok cap (sublist 0 u oc ++ oc') dst.
Proof.
  intros cap oc dst u oc' [(-> & -> & ->) | (Hfc & Hoc)] Hu Hl.
  - left. assert (u = 0) by lia. subst u. apply Zlength_nil_inv in Hl. subst oc'. auto.
  - right. split; auto. rewrite Zlength_app, Zlength_sublist by lia. lia.
Qed.

End CM_Multi3Null_1.
