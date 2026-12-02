(* FS3 one-shot: a single Zstandard frame meets Spec_api6.sel_agrees for any selection.  sel_agrees restricts the
   claims of oneshot_sel to series where no frame without a selected DDict follows a selected one (C3's F4 decodes a
   frame with a selected DDict for that frame only); a series of one frame has no following frame.  The streaming
   decoder's single-pass shortcut (it decodes exactly one frame with ZSTD_decompress_usingDDict) needs this to use
   the one-shot claim with the selection. *)
Require Import Zstd.proof.zstd.Spec_api6 Zstd.proof.model.ParamsH.

(* a header zstd parses as a Zstandard frame (frame type 0) is not a skippable frame's *)
Lemma o3s_not_skippable: forall s h, get_frame_header s = FH_ok h -> fh_frameType h = 0 ->
  is_skippable_magic (le_field s 0 4) = false.
Proof.
  intros s h Hh Ht. destruct (is_skippable_magic (le_field s 0 4)) eqn:Ek; [| reflexivity]. exfalso.
  unfold get_frame_header in Hh. cbv zeta in Hh.
  destruct (Zlength s <? 5).
  - destruct (Zlength s >? 0); [destruct (_ && _)%bool |]; discriminate.
  - destruct (le_field s 0 4 =? ZSTD_MAGICNUMBER) eqn:Em.
    + apply Z.eqb_eq in Em. rewrite Em in Ek. discriminate.
    + cbn [negb] in Hh. rewrite Ek in Hh.
      destruct (Zlength s <? ZSTD_SKIPPABLEHEADERSIZE); [discriminate |].
      inversion Hh; subst h. discriminate.
Qed.

Lemma sel_agrees_one_frame: forall (md: dmode) (sel: Z -> option dict_model) (x: list Z) (h: frame_header),
  get_frame_header_m (md_magicless md) x = FH_ok h -> fh_frameType h = 0 ->
  frame_compressed_size_m (md_magicless md) x = Some (Zlength x) -> sel_agrees md sel x.
Proof.
  intros md sel x h Hh Ht Hfc. unfold sel_agrees. cbn [later_ids_n].
  destruct (Zlength x <? starting_len (md_magicless md)); [exact I |].
  assert (Hk: (negb (md_magicless md) && is_skippable_magic (le_field x 0 4))%bool = false).
  { destruct (md_magicless md); [reflexivity |]. cbn [negb andb].
    exact (o3s_not_skippable x h Hh Ht). }
  rewrite Hk. split; [discriminate |]. rewrite Hfc. intros _.
  rewrite skipn_all2 by (rewrite Zlength_correct, Nat2Z.id; lia).
  destruct (length x) as [| f]; cbn [later_ids_n]; [exact I |].
  replace (Zlength (@nil Z) <? starting_len (md_magicless md)) with true; [exact I |].
  symmetry. apply Z.ltb_lt. rewrite Zlength_nil. unfold starting_len, ZSTD_FRAMEHEADERSIZE_PREFIX.
  destruct (md_magicless md); lia.
Qed.
