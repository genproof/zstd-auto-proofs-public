(* FS3 one-shot frames, ZSTD_decompressMultiFrame on C3: the series on which C3's per-frame DDict (fix F4) and the
   model's walk agree (Spec_api6.sel_agrees), followed frame by frame along the loop.

   C3 loads a frame's selected DDict for that frame only and keeps falling back to the call's DDict (replaced once,
   by the first selected DDict, when it is the context's local one); the model (Params.walk_m) falls back to the
   dictionary of the previous frame.  sel_agrees holds when no Zstandard frame without a selected Dictionary_ID
   follows a selected one.  Along the loop the rest of the source satisfies later_ids_n from the current offset,
   with `seen` telling whether a selected frame was decoded already (ag_rest). *)
Require Import Zstd.proof.dec.v3.FS.frames.Frames3Model.
Require Import Zstd.proof.model.ParamsH.
Local Open Scope Z_scope.

(* ---------- a decoded frame takes at least one byte ---------- *)

Lemma le_field_nonneg: forall l i k, bytes_ok l -> 0 <= le_field l i k.
Proof.
  intros l i k Hb. unfold le_field, slice.
  assert (Hs: bytes_ok (firstn (Z.to_nat k) (skipn (Z.to_nat i) l))).
  { unfold bytes_ok in *. apply Forall_firstn. apply Forall_skipn. exact Hb. }
  exact (le_value_nonneg _ Hs).
Qed.

Lemma blocks_size_pos: forall f s k nb, bytes_ok s -> blocks_size f s = Some (k, nb) -> 0 < k.
Proof.
  induction f as [|f IH]; intros s k nb Hb H; cbn [blocks_size] in H; [discriminate|].
  destruct (cblock_size s) as [c|] eqn:Ec; [|discriminate].
  assert (Hc: 0 <= c).
  { unfold cblock_size in Ec. destruct (Zlength s <? ZSTD_blockHeaderSize); [discriminate|].
    destruct (bp_type (block_props_of s) =? 1); [injection Ec as <-; lia|].
    destruct (bp_type (block_props_of s) =? 3); [discriminate|]. injection Ec as <-.
    unfold block_props_of. cbn [bp_origSize]. apply Z.shiftr_nonneg. apply le_field_nonneg. exact Hb. }
  destruct (ZSTD_blockHeaderSize + c >? Zlength s); [discriminate|].
  destruct (bp_last (block_props_of s) =? 1).
  - injection H as <- _. unfold ZSTD_blockHeaderSize. lia.
  - destruct (blocks_size f (skipn (Z.to_nat (ZSTD_blockHeaderSize + c)) s)) as [[k' nb']|] eqn:E; [|discriminate].
    injection H as <- _.
    assert (0 < k').
    { refine (IH _ _ nb' _ E). unfold bytes_ok in *. apply Forall_skipn. exact Hb. }
    unfold ZSTD_blockHeaderSize. lia.
Qed.

Lemma gfh_hs_pos: forall s h, bytes_ok s -> get_frame_header s = FH_ok h -> 6 <= fh_headerSize h.
Proof.
  intros s h Hb H. unfold get_frame_header in H.
  destruct (Zlength s <? 5).
  { destruct (Zlength s >? 0); [destruct (_ && _)%bool|]; discriminate. }
  destruct (negb (le_field s 0 4 =? ZSTD_MAGICNUMBER)).
  { destruct (is_skippable_magic (le_field s 0 4)); [|discriminate].
    destruct (Zlength s <? ZSTD_SKIPPABLEHEADERSIZE); [discriminate|].
    injection H as <-. cbn [fh_headerSize]. unfold ZSTD_SKIPPABLEHEADERSIZE. lia. }
  pose proof (frm_hs_range _ (frm_byte_at_bound s 4 Hb)) as Hr.
  destruct (Zlength s <? fhd_header_size (byte_at s 4)); [discriminate|].
  destruct (negb (Z.land (byte_at s 4) 8 =? 0)); [discriminate|].
  destruct (_ && _)%bool; [discriminate|].
  injection H as <-. cbn [fh_headerSize]. lia.
Qed.

Lemma gfh_m_hs_pos: forall mg s h, bytes_ok s -> get_frame_header_m mg s = FH_ok h -> 2 <= fh_headerSize h.
Proof.
  intros [|] s h Hb H; cbn [get_frame_header_m negb] in H.
  - destruct (Zlength s <? 1); [discriminate|].
    destruct (get_frame_header (magic_bytes ++ s)) as [|k|h'] eqn:G; try discriminate.
    injection H as <-. cbn [fh_unshift fh_headerSize].
    pose proof (gfh_hs_pos _ _ (f3m_bytes_ok _ Hb) G). lia.
  - pose proof (gfh_hs_pos _ _ Hb H). lia.
Qed.

(* the size of a frame the model finds is positive *)
Lemma fcs_m_pos: forall mg s k, bytes_ok s -> frame_compressed_size_m mg s = Some k -> 0 < k.
Proof.
  intros mg s k Hb H.
  assert (Hblk: forall h, get_frame_header_m mg s = FH_ok h ->
            match blocks_size (length (skipn (Z.to_nat (fh_headerSize h)) s)) (skipn (Z.to_nat (fh_headerSize h)) s) with
            | None => None
            | Some (k0, _) =>
                if fh_checksumFlag h =? 1
                then if Zlength s - (fh_headerSize h + k0) <? 4 then None else Some (fh_headerSize h + k0 + 4)
                else Some (fh_headerSize h + k0)
            end = Some k -> 0 < k).
  { intros h Hh E. pose proof (gfh_m_hs_pos _ _ _ Hb Hh) as Hp.
    destruct (blocks_size _ _) as [[k0 nb]|] eqn:Eb; [|discriminate].
    assert (0 < k0) by (eapply blocks_size_pos; [| exact Eb]; unfold bytes_ok in *; apply Forall_skipn; exact Hb).
    destruct (fh_checksumFlag h =? 1); [destruct (_ <? 4)|]; try discriminate; injection E as <-; lia. }
  destruct mg; cbn [frame_compressed_size_m negb] in H.
  - destruct (get_frame_header_m true s) as [|k'|h] eqn:Eh; try discriminate. first [exact (Hblk h eq_refl H) | exact (Hblk h Eh H)].
  - unfold frame_compressed_size in H.
    destruct ((Zlength s >=? ZSTD_SKIPPABLEHEADERSIZE) && is_skippable_magic (le_field s 0 4))%bool.
    + unfold skippable_frame_size in H. destruct (Zlength s <? ZSTD_SKIPPABLEHEADERSIZE); [discriminate|].
      destruct (_ >? _); [discriminate|]. injection H as <-.
      pose proof (le_field_nonneg s 4 4 Hb). unfold ZSTD_SKIPPABLEHEADERSIZE. lia.
    + destruct (get_frame_header s) as [|k'|h] eqn:Eh; try discriminate.
      first [exact (Hblk h eq_refl H) | exact (Hblk h Eh H)].
Qed.

(* ---------- later_ids_n ---------- *)

(* whether the selection finds the Dictionary_ID of the Zstandard frame at the start of t (later_ids_n's `found`);
   as in later_ids_n, a frame whose header does not parse counts as found (its decoding fails under any DDict) *)
Definition fr_found (mg: bool) (sel: Z -> option dict_model) (t: list Z) : bool :=
  match get_frame_header_m mg t with
  | FH_ok h => match sel (fh_dictID h) with Some _ => true | None => false end
  | _ => true
  end.

(* a Zstandard frame (not a skippable one) whose compressed size the model finds has a header that parses *)
Lemma fcs_m_header: forall mg s k,
  (negb mg && is_skippable_magic (le_field s 0 4))%bool = false ->
  frame_compressed_size_m mg s = Some k -> exists h, get_frame_header_m mg s = FH_ok h.
Proof.
  intros mg s k Hsk Hk. destruct (get_frame_header_m mg s) as [|k'|h] eqn:Eg; [| |exists h; reflexivity];
  exfalso; destruct mg; cbn [negb andb] in Hsk;
  unfold frame_compressed_size_m in Hk; cbn [negb] in Hk;
  try (rewrite Eg in Hk; discriminate Hk);
  unfold frame_compressed_size in Hk; rewrite Hsk, Bool.andb_false_r in Hk;
  change (get_frame_header s) with (get_frame_header_m false s) in Hk; rewrite Eg in Hk; discriminate Hk.
Qed.

(* more fuel claims more frames *)
Lemma later_ids_mono: forall f1 f2 mg sel seen s, (f2 <= f1)%nat ->
  later_ids_n f1 mg sel seen s -> later_ids_n f2 mg sel seen s.
Proof.
  induction f1 as [|f1 IH]; intros f2 mg sel seen s Hle H.
  - replace f2 with O by lia. exact I.
  - destruct f2 as [|f2]; [exact I|]. cbn [later_ids_n] in *.
    destruct (Zlength s <? starting_len mg); [exact I|].
    destruct (negb mg && is_skippable_magic (le_field s 0 4))%bool.
    + destruct (skippable_frame_size s); [apply (IH f2); [lia | exact H] | exact I].
    + destruct H as [H1 H2]. split; [exact H1|].
      destruct (frame_compressed_size_m mg s); [| exact I].
      intros Hk. apply (IH f2); [lia | apply H2; exact Hk].
Qed.

(* without a selection every series agrees *)
Lemma later_ids_none: forall f mg s, later_ids_n f mg sel_none false s.
Proof.
  induction f as [|f IH]; intros mg s; cbn [later_ids_n]; [exact I|].
  destruct (Zlength s <? starting_len mg); [exact I|].
  destruct (negb mg && is_skippable_magic (le_field s 0 4))%bool eqn:Esk.
  - destruct (skippable_frame_size s); [apply IH | exact I].
  - split; [intros E; discriminate E|].
    destruct (frame_compressed_size_m mg s) as [k|] eqn:Ek; [| exact I]. intros _.
    destruct (fcs_m_header _ _ _ Esk Ek) as [h Eh]. rewrite Eh. apply IH.
Qed.

Lemma sel_agrees_none: forall md s, sel_agrees md sel_none s.
Proof. intros. apply later_ids_none. Qed.

(* the rest t of the source from the loop's offset, seen: a selected frame was decoded already *)
Definition ag_rest (mg: bool) (sel: Z -> option dict_model) (seen: bool) (t: list Z) : Prop :=
  later_ids_n (S (length t)) mg sel seen t.

Lemma ag_rest_init: forall md sel s, sel_agrees md sel s -> ag_rest (md_magicless md) sel false s.
Proof. intros. exact H. Qed.

Lemma length_skipn_lt: forall (t: list Z) k, 0 < k <= Zlength t ->
  (S (length (skipn (Z.to_nat k) t)) <= length t)%nat.
Proof. intros t k Hk. rewrite skipn_length. rewrite Zlength_correct in Hk. lia. Qed.

(* a skippable frame of k bytes *)
Lemma ag_rest_skip: forall sel seen t k, bytes_ok t -> starting_len false <= Zlength t ->
  is_skippable_magic (le_field t 0 4) = true -> skippable_frame_size t = Some k ->
  ag_rest false sel seen t -> ag_rest false sel seen (skipn (Z.to_nat k) t).
Proof.
  intros sel seen t k Hb Hl Hm Hk H. unfold ag_rest in *. cbn [later_ids_n] in H.
  replace (Zlength t <? starting_len false) with false in H by (symmetry; apply Z.ltb_ge; lia).
  rewrite Hm in H. cbn [negb andb] in H. rewrite Hk in H.
  pose proof (skippable_frame_size_bound t k Hb Hk). unfold ZSTD_SKIPPABLEHEADERSIZE in *.
  apply (later_ids_mono (length t)); [apply length_skipn_lt; lia | exact H].
Qed.

(* a Zstandard frame of k bytes: the frame is selected if one before was, and afterwards seen includes it *)
Lemma ag_rest_frame: forall mg sel seen t k, bytes_ok t -> starting_len mg <= Zlength t ->
  (mg = true \/ is_skippable_magic (le_field t 0 4) = false) ->
  frame_compressed_size_m mg t = Some k -> k <= Zlength t ->
  ag_rest mg sel seen t ->
  (seen = true -> fr_found mg sel t = true) /\ ag_rest mg sel (seen || fr_found mg sel t)%bool (skipn (Z.to_nat k) t).
Proof.
  intros mg sel seen t k Hb Hl Hm Hk Hkl H. unfold ag_rest in *. cbn [later_ids_n] in H.
  replace (Zlength t <? starting_len mg) with false in H by (symmetry; apply Z.ltb_ge; lia).
  replace (negb mg && is_skippable_magic (le_field t 0 4))%bool with false in H
    by (destruct Hm as [-> | ->]; [reflexivity | destruct mg; reflexivity]).
  destruct H as [H1 H2]. rewrite Hk in H2. pose proof (fcs_m_pos _ _ _ Hb Hk) as Hp.
  split; [exact H1|].
  apply (later_ids_mono (length t)); [apply length_skipn_lt; lia | exact (H2 Hp)].
Qed.

(* after a selected frame, the Zstandard frame at the start of t is selected too *)
Lemma ag_rest_found: forall mg sel seen t, starting_len mg <= Zlength t ->
  (mg = true \/ is_skippable_magic (le_field t 0 4) = false) ->
  ag_rest mg sel seen t -> seen = true -> fr_found mg sel t = true.
Proof.
  intros mg sel seen t Hl Hm H Hs. unfold ag_rest in H. cbn [later_ids_n] in H.
  replace (Zlength t <? starting_len mg) with false in H by (symmetry; apply Z.ltb_ge; lia).
  replace (negb mg && is_skippable_magic (le_field t 0 4))%bool with false in H
    by (destruct Hm as [-> | ->]; [reflexivity | destruct mg; reflexivity]).
  exact (proj1 H Hs).
Qed.
