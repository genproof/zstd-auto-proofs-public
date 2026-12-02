(* FS3 one-shot frames, ZSTD_decompressMultiFrame on C3: fix F4's local `ddict` frame by frame.

   With a DDict and the selection, C3 begins a frame with loadDDict: the set's DDict of the frame's Dictionary_ID if
   the hash set has one (Multi3Res.mf_probe on `ddict`), else `ddict`; and replaces `ddict` by that DDict only when
   `ddict` is the context's local DDict (mf_upd).  The model (Params.walk_m) falls back to the dictionary of the
   previous frame instead, which is the previous code's `ddict` (mf_probe applied to it frame after frame): the loop
   keeps that one as a ghost gq next to C3's qv.  The two differ only after a selected frame (Multi3Agree.ag_rest's
   seen), and on the series where the specification makes its claims (sel_agrees) every later Zstandard frame is
   selected, so both begin it with the same DDict. *)
Require Export Zstd.proof.dec.v3.FS.frames.Multi3Pp Zstd.proof.dec.v3.FS.frames.Multi3Agree.
Require Import Zstd.proof.dec.v3.FS.frames.Multi3FD.
Local Open Scope logic.

Section CM_Multi3F4_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.

(* `ddict` after the probe of C3's fix F4: replaced by the set's DDict only when it is the context's local DDict dl *)
Definition mf_upd (pr: dparams) (sp: val) (a: darg) (l: list (val * ddict_st)) (tbl: list val) (qv dl: val)
    (sfr: list Z) : val :=
  if andb (sel_on pr sp) (negb (veqb (darg_ddict a) nullval)) then
    match get_frame_header_m (dp_fmt pr =? 1) sfr with
    | FH_ok h =>
        let x := hs_probe l tbl (fh_dictID h) in
        if eq_dec x nullval then qv else if eq_dec qv dl then x else qv
    | _ => qv
    end
  else qv.

(* the claims of the specification are made under sel_agrees for the loop's selection *)
Definition mf_ag (pr: dparams) (sp: val) (a: darg) (l: list (val * ddict_st)) (tbl: list val) (s: list Z) : Prop :=
  sel_agrees (dmode_of pr) (mf_sel pr sp a l tbl) s.

Lemma mf_sel_none: forall pr sp a l tbl, sel_on pr sp = false \/ darg_ddict a = nullval ->
  mf_sel pr sp a l tbl = sel_none.
Proof.
  intros pr sp a l tbl H. unfold mf_sel.
  replace (andb (sel_on pr sp) (negb (veqb (darg_ddict a) nullval))) with false; [reflexivity |].
  destruct H as [-> | ->]; [reflexivity |]. rewrite veqb_refl. destruct (sel_on pr sp); reflexivity.
Qed.

Lemma mf_sel_psel: forall pr sp a l tbl, sel_on pr sp = true -> darg_ddict a <> nullval ->
  mf_sel pr sp a l tbl = psel l tbl.
Proof.
  intros pr sp a l tbl Hs Hn. unfold mf_sel. rewrite Hs.
  replace (veqb (darg_ddict a) nullval) with false; [reflexivity |].
  unfold veqb. destruct (Val.eq (darg_ddict a) nullval); [contradiction | reflexivity].
Qed.

Lemma mf_ag_none: forall pr sp a l tbl s, sel_on pr sp = false \/ darg_ddict a = nullval -> mf_ag pr sp a l tbl s.
Proof. intros. unfold mf_ag. rewrite mf_sel_none by auto. apply sel_agrees_none. Qed.

Lemma mf_upd_cases: forall pr sp a l tbl qv dl sfr,
  mf_upd pr sp a l tbl qv dl sfr = qv \/ mf_upd pr sp a l tbl qv dl sfr = mf_probe pr sp a l tbl qv sfr.
Proof.
  intros. unfold mf_upd, mf_probe. destruct (andb _ _); auto.
  destruct (get_frame_header_m _ _); auto. destruct (eq_dec _ nullval); auto. destruct (eq_dec qv dl); auto.
Qed.

Lemma mf_upd_off: forall pr sp a l tbl qv dl sfr,
  andb (sel_on pr sp) (negb (veqb (darg_ddict a) nullval)) = false -> mf_upd pr sp a l tbl qv dl sfr = qv.
Proof. intros. unfold mf_upd. rewrite H. reflexivity. Qed.

Lemma mf_upd_nohdr: forall pr sp a l tbl qv dl sfr,
  (forall h, get_frame_header_m (dp_fmt pr =? 1) sfr <> FH_ok h) -> mf_upd pr sp a l tbl qv dl sfr = qv.
Proof.
  intros. unfold mf_upd. destruct (andb _ _); auto.
  destruct (get_frame_header_m _ sfr) eqn:E; auto. exfalso. eapply H; eauto.
Qed.

Lemma mf_upd_hit: forall pr sp a l tbl qv dl sfr h,
  sel_on pr sp = true -> darg_ddict a <> nullval -> get_frame_header_m (dp_fmt pr =? 1) sfr = FH_ok h ->
  mf_upd pr sp a l tbl qv dl sfr =
    (if eq_dec (hs_probe l tbl (fh_dictID h)) nullval then qv
     else if eq_dec qv dl then hs_probe l tbl (fh_dictID h) else qv).
Proof.
  intros. unfold mf_upd. rewrite H, H1.
  replace (veqb (darg_ddict a) nullval) with false; [reflexivity|].
  unfold veqb. destruct (Val.eq _ _); congruence.
Qed.

(* the previous code's `ddict` (the ghost) after the probe: unchanged, or the DDict C3 loads *)
Lemma mf_probe_cases: forall pr sp a l tbl gq qv sfr,
  mf_probe pr sp a l tbl gq sfr = gq \/ mf_probe pr sp a l tbl gq sfr = mf_probe pr sp a l tbl qv sfr.
Proof.
  intros. unfold mf_probe. destruct (andb _ _); auto.
  destruct (get_frame_header_m _ _); auto. destruct (eq_dec _ nullval); auto.
Qed.

(* `ddict` stays the local DDict only if the frame is begun with it *)
Lemma mf_upd_loc: forall pr sp a l tbl qv d dcur sfr,
  darg_local d a = true -> (qv = darg_ddict a -> dcur = d) ->
  mf_upd pr sp a l tbl qv (df_local dcur) sfr = darg_ddict a -> mf_probe pr sp a l tbl qv sfr = darg_ddict a.
Proof.
  intros pr sp a l tbl qv d dcur sfr Hl Hloc E. unfold mf_upd, mf_probe in *.
  destruct (andb _ _); auto. destruct (get_frame_header_m _ _); auto.
  destruct (eq_dec _ nullval); auto. destruct (eq_dec qv (df_local dcur)) as [E2 | E2]; auto.
  exfalso. apply E2. rewrite (Hloc E). unfold darg_local in Hl. apply andb_prop in Hl. destruct Hl as [Hq _].
  apply veqb_true in Hq. congruence.
Qed.

(* the selection of a frame whose Dictionary_ID the hash set finds, when that DDict has a model *)
Lemma mf_found_psel: forall pr sp a l tbl shk h dm W d shd cap dst,
  sel_on pr sp = true -> hs_inv l tbl -> msel_ok W d l a shk shd cap dst ->
  hs_probe l tbl (fh_dictID h) <> nullval ->
  darg_model (mf_dict a l shk (hs_probe l tbl (fh_dictID h))) = Some dm ->
  psel l tbl (fh_dictID h) = Some dm.
Proof.
  intros pr sp a l tbl shk h dm W d shd cap dst Hs Hi Hok E0 Hd.
  unfold psel. rewrite if_false by exact E0.
  set (x := hs_probe l tbl (fh_dictID h)) in *.
  pose proof (mfd_probe_in l tbl (fh_dictID h) Hi E0) as Hin. fold x in Hin.
  destruct (find (fun e => veqb (fst e) x) l) as [e|] eqn:Ef.
  2:{ exfalso. apply in_map_iff in Hin. destruct Hin as [e [He1 He2]].
      eapply find_none in Ef; [|exact He2]. unfold veqb in Ef.
      destruct (Val.eq (fst e) x); [discriminate|contradiction]. }
  pose proof (find_some _ _ Ef) as [Hel Hex]. unfold veqb in Hex.
  destruct (Val.eq (fst e) x) as [Hfx|]; [|discriminate]. clear Hex.
  rewrite <- Hd. unfold mf_dict. destruct (veqb x (darg_ddict a)) eqn:Eq.
  - unfold veqb in Eq. destruct (Val.eq x (darg_ddict a)) as [Exa|]; [|discriminate].
    destruct a as [| | y buf sh]; simpl in Exa; try (subst; contradiction).
    simpl.
    assert (Hy: y = dd_x (dx_q y) (snd e))
      by (apply (msel_entry W d l (DA_ddict y buf sh) shk shd cap dst Hok y buf sh (snd e) eq_refl);
          rewrite <- Exa, <- Hfx; destruct e; exact Hel).
    rewrite Hfx, Exa, <- Hy. reflexivity.
  - rewrite Ef. simpl. rewrite Hfx. reflexivity.
Qed.

(* C3's `ddict` and the ghost differ after the frame only if they differed before or the frame was selected *)
Lemma mf_switch: forall pr sp a l tbl shk gq qv dl sfr W d shd cap dst,
  (sel_on pr sp = true -> hs_inv l tbl) -> (sel_on pr sp = true -> msel_ok W d l a shk shd cap dst) ->
  (darg_ddict a <> nullval -> darg_model (mf_dict a l shk (mf_probe pr sp a l tbl qv sfr)) <> None) ->
  mf_upd pr sp a l tbl qv dl sfr <> mf_probe pr sp a l tbl gq sfr ->
  qv <> gq \/ fr_found (dp_fmt pr =? 1) (mf_sel pr sp a l tbl) sfr = true.
Proof.
  intros pr sp a l tbl shk gq qv dl sfr W d shd cap dst Hh Hok Hm E.
  unfold mf_upd, mf_probe, fr_found, mf_sel in *.
  destruct (sel_on pr sp) eqn:Hs; cbn [andb] in *; [| left; congruence].
  destruct (negb (veqb (darg_ddict a) nullval)) eqn:Hn; [| left; congruence].
  destruct (get_frame_header_m (dp_fmt pr =? 1) sfr) as [| k | h]; [left; congruence | left; congruence |].
  destruct (eq_dec (hs_probe l tbl (fh_dictID h)) nullval) as [N | N]; [left; congruence |].
  assert (Hn': darg_ddict a <> nullval) by (intros Ez; rewrite Ez, veqb_refl in Hn; discriminate).
  specialize (Hm Hn').
  right. destruct (darg_model (mf_dict a l shk (hs_probe l tbl (fh_dictID h)))) as [dm |] eqn:Ed; [| contradiction].
  rewrite (mf_found_psel pr sp a l tbl shk h dm W d shd cap dst Hs (Hh eq_refl) (Hok eq_refl) N Ed).
  reflexivity.
Qed.

(* a selected frame whose header parses is begun with the same DDict from either variable (a frame whose header
   does not parse counts as selected, but there each variable stays as it is; that frame fails under any DDict) *)
Lemma mf_same_found: forall pr sp a l tbl gq qv sfr,
  (exists h, get_frame_header_m (dp_fmt pr =? 1) sfr = FH_ok h) ->
  fr_found (dp_fmt pr =? 1) (mf_sel pr sp a l tbl) sfr = true ->
  mf_probe pr sp a l tbl gq sfr = mf_probe pr sp a l tbl qv sfr.
Proof.
  intros pr sp a l tbl gq qv sfr [h0 Eh] H. unfold fr_found, mf_sel, mf_probe in *. rewrite Eh in *.
  destruct (andb _ _).
  - unfold psel in H. destruct (eq_dec (hs_probe l tbl (fh_dictID h0)) nullval); [discriminate | reflexivity].
  - discriminate.
Qed.

(* the loop's agreement fact (Multi3_body.mf_pi's last field) at a Zstandard frame whose header parses: under
   sel_agrees, both variables begin it with the same DDict *)
Lemma mf_ghost_eq: forall pr sp a l tbl gq qv s off,
  (mf_ag pr sp a l tbl s -> exists seen, ag_rest (dp_fmt pr =? 1) (mf_sel pr sp a l tbl) seen (sublist off (Zlength s) s)
     /\ (qv <> gq -> seen = true)) ->
  starting_len (dp_fmt pr =? 1) <= Zlength (sublist off (Zlength s) s) ->
  ((dp_fmt pr =? 1) = true \/ is_skippable_magic (le_field (sublist off (Zlength s) s) 0 4) = false) ->
  (exists h, get_frame_header_m (dp_fmt pr =? 1) (sublist off (Zlength s) s) = FH_ok h) ->
  mf_ag pr sp a l tbl s ->
  mf_probe pr sp a l tbl gq (sublist off (Zlength s) s) = mf_probe pr sp a l tbl qv (sublist off (Zlength s) s).
Proof.
  intros pr sp a l tbl gq qv s off Hag Hl Hm Hh Ha. destruct (Hag Ha) as (seen & Hr & Hsw).
  destruct (Val.eq qv gq) as [<- | Ne]; [reflexivity |].
  apply mf_same_found; [exact Hh |]. eapply ag_rest_found; eauto.
Qed.

(* the ghost's dictionary after the frame has a model when the loaded one has *)
Lemma mf_ghost_cur: forall pr sp a l tbl shk gq qv sfr,
  darg_model (mf_dict a l shk (mf_probe pr sp a l tbl qv sfr)) <> None ->
  darg_model (mf_dict a l shk gq) <> None ->
  darg_model (mf_dict a l shk (mf_probe pr sp a l tbl gq sfr)) <> None.
Proof.
  intros pr sp a l tbl shk gq qv sfr H1 H2.
  destruct (mf_probe_cases pr sp a l tbl gq qv sfr) as [E | E]; rewrite E; auto.
Qed.

(* `if (ddict == dctx->ddictLocal)`: the variable is valid (Multi3QV), the local DDict NULL or its struct *)
Lemma ddict_any_vp (q: val) : ddict_any q |-- valid_pointer q.
Proof.
  unfold ddict_any, ddict_failed. Intros n db.
  sep_apply (field_at_valid_ptr0 Ews (Tstruct _ZSTD_DDict_s noattr) (DOT _dictBuffer) db q); auto.
  repeat apply sepcon_valid_pointer1; apply derives_refl.
Qed.

Lemma msel_local_valid: forall DENT gv p pr sp dcur l tbl shk a am hb, sel_on pr sp = true ->
  msel_res DENT gv p pr sp dcur l tbl shk a am hb |-- valid_pointer (df_local dcur).
Proof.
  intros DENT gv p pr sp dcur l tbl shk a am hb Hs. unfold msel_res. rewrite Hs.
  do 3 apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
  unfold dgroup. apply sepcon_valid_pointer2. unfold local_rep.
  destruct (eq_dec (df_local dcur) nullval) as [E | E]; [rewrite E; apply valid_pointer_null |].
  destruct (df_lx dcur) as [[x buf] |].
  - Intros. match goal with H: dx_q x = _ |- _ => rewrite <- H end. apply mf_rep_valid.
  - apply ddict_any_vp.
Qed.

Lemma mf_qv_local_eq: forall DENT gv p pr sp d l tbl shk a W shd cap dst dcur qv am hb R,
  sel_on pr sp = true -> msel_ok W d l a shk shd cap dst ->
  (darg_local d a = true -> ~ In (darg_ddict a) (map fst l)) ->
  qv_ok pr sp a l qv -> dc_ok pr sp l d dcur -> (darg_local d a = true -> qv = darg_ddict a -> dcur = d) ->
  (R |-- msel_res DENT gv p pr sp dcur l tbl shk a am hb * darg_res3 DENT gv pr sp d a * TT) ->
  R |-- denote_tc_test_eq qv (df_local dcur).
Proof.
  intros DENT gv p pr sp d l tbl shk a W shd cap dst dcur qv am hb R Hs Hok Hg Hq Hdc Hloc HR.
  apply denote_tc_test_eq_split; (eapply derives_trans; [exact HR |]); apply sepcon_valid_pointer1.
  - apply (mf_qv_valid DENT gv p pr sp d l tbl shk a W shd cap dst dcur qv am hb); auto.
  - apply sepcon_valid_pointer1. apply msel_local_valid; auto.
Qed.

End CM_Multi3F4_1.
