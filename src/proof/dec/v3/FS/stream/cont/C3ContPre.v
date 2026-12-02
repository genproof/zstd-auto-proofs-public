(* ZSTD_checkContinuity in ZSTD_decompressContinue (streaming), C3: when the output starts a new segment the code
   compares previousDstEnd with prefixStart (pointer equality) and, when they differ, subtracts them. CompCert
   defines the comparison only on weakly valid pointers (or NULL against NULL), and the subtraction only in one
   block, so the call needs, besides cont_pre_ok's facts: the comparison's validity from the witnesses lent to the
   call (the output array, the DDict content of an HL_dict layout, W), and prefixStart = NULL when previousDstEnd
   is NULL. *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Specs.
Require Import Zstd.proof.dec.v3.FS.stream.cont.C3Base.
Local Open Scope logic.

Section CM_C3ContPre_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.

(* two pointers of one block compare when both are weakly valid *)
Lemma test_eq_same_wvp (P: mpred) p q :
  isptr p -> isptr q -> sameblock p q = true ->
  (P |-- weak_valid_pointer p) -> (P |-- weak_valid_pointer q) -> P |-- denote_tc_test_eq p q.
Proof.
  intros Hp Hq Hs HP HQ. destruct p; try contradiction. destruct q; try contradiction.
  Transparent denote_tc_test_eq. unfold denote_tc_test_eq, test_eq_ptrs. Opaque denote_tc_test_eq.
  rewrite Hs. apply andp_right; auto.
Qed.

Lemma cont_pre_ps fs l dd o b ofs W :
  lay_fields fs l -> lay_dd l dd -> lay_at l o -> lay_wit W l -> dd_gap ->
  writable_share (oa_sh o) -> 0 <= oa_d o -> 0 <= oa_cap o -> oa_d o + oa_cap o <= oa_N o ->
  oa_base o = Vptr b ofs ->
  cont_moves fs (offset_val (oa_d o) (oa_base o)) (oa_cap o) = true ->
  (pws_pred (pw_bytes (oa_sh o) (oa_N o) (oa_c o) (oa_base o) :: lay_W l ++ W)
     |-- denote_tc_test_eq (fs_previousDstEnd fs) (fs_prefixStart fs)) /\
  (fs_previousDstEnd fs = nullval -> fs_prefixStart fs = nullval).
Proof.
  intros Lf Ld Hl Hw Hg Hsh Hd Hcap Hdc Eb Hm. rewrite pws_cons_bytes, pws_app, Eb.
  assert (Hni: sepalg.nonidentity (oa_sh o)) by (apply readable_nonidentity, writable_readable; auto).
  assert (Hc0: 0 < oa_cap o)
    by (unfold cont_moves in Hm; destruct (Z.ltb_spec 0 (oa_cap o)); [lia | discriminate]).
  destruct l as [ | eb ec gp | bb pe od | bb ps pe e]; simpl in Hl.
  - (* no dictionary, no segment: both NULL *)
    destruct Lf as ((G0 & P2 & P3 & P4) & P1). rewrite P1, P2. split; [apply test_eq_nn | auto].
  - (* the dictionary prefix [eb, eb + |ec|) *)
    destruct Lf as ((Hpe & G0 & P2 & P3 & P4) & P1). rewrite P1, P2.
    split; [| intros E; destruct eb; try contradiction; discriminate].
    destruct Hw as (Hle & [-> | (-> & -> & Hv)]).
    + destruct (Hg dd eb ec 1 Ld) as (_ & Hec & _). specialize (Hec eq_refl).
      unfold lay_W, pws_pred; simpl. rewrite sepcon_emp.
      destruct eb as [| | | | | b' ofs']; try contradiction.
      apply test_eq_same_wvp; [exact I | exact I | simpl; apply peq_true | |].
      * apply sepcon_weak_valid_pointer2, sepcon_weak_valid_pointer1.
        apply arr_wvp; [apply readable_nonidentity, writable_readable, writable_Ews | lia | lia].
      * apply sepcon_weak_valid_pointer2, sepcon_weak_valid_pointer1.
        rewrite <- (isptr_offset_val_zero (Vptr b' ofs')) at 2 by exact I.
        apply arr_wvp; [apply readable_nonidentity, writable_readable, writable_Ews | lia | lia].
    + rewrite Zlength_nil, isptr_offset_val_zero by exact Hpe.
      unfold lay_W, pws_pred; simpl. rewrite sepcon_emp.
      assert (Hwv: pws_pred W |-- weak_valid_pointer eb)
        by (eapply derives_trans; [exact Hv | apply valid_pointer_weak]).
      apply test_eq_same_wvp; [exact Hpe | exact Hpe | destruct eb; try contradiction; simpl; apply peq_true | |];
        apply sepcon_weak_valid_pointer2, sepcon_weak_valid_pointer2; exact Hwv.
  - (* a stuck layout has capacity 0: the output does not move *)
    destruct Hl as (_ & _ & Hc). lia.
  - (* a segment [ps, pe) of the output array *)
    destruct Hl as (-> & Hps & HpeN & Hpsd & He). rewrite Eb in Lf. destruct Lf as (G0 & _ & Hpp & P1 & P2 & _).
    rewrite P1, P2. split.
    + unfold lay_W, pws_pred; simpl. rewrite emp_sepcon. apply arr_test_eq_pp; auto; lia.
    + intros E. discriminate.
Qed.

End CM_C3ContPre_1.
