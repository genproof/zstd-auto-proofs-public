(* FS3 streaming, case zdss_load: the case up to the computation of loadedSize (nextSrcSize,
   isSkipFrame, limitCopy into inBuff); the rest (ld_rest) is P_ld_rest.  Port of v2 StreamSeg_load.seg_load_ok. *)
Require Import Zstd.proof.dec.v3.FS.stream.load.L3Stmts Zstd.proof.dec.v3.FS.stream.load.L3Dsub.
Require Import Zstd.proof.dec.v3.FS.stream.load.L3Ex Zstd.proof.dec.v3.FS.stream.load.L3Null.
Local Open Scope logic.

Section CM_L3VTop_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


(* the rest of the case, from ld_join (it never falls through: break or return), with the exact claim of the loop
   state at the case's start *)
Definition P_ld_rest : Prop :=
  forall (Espec: OracleKind) DENT TABS BR a k0 sv ipc opc oc dl E L R,
  DENT_OK DENT -> TABS_OK TABS -> dsa_ok a -> start_ok a ->
  call_inv a k0 sv ipc opc oc dl -> (dc_stable (a_st a) = false -> sublist opc (a_osz a) oc = sublist opc (a_osz a) (a_oc a)) ->
  sf_stage (c3_s k0) = zdss_load ->
  fs_expected (c3_fs k0) = vlong E -> 0 <= E < 2 ^ 32 ->
  L = Z.min (E - fp_inpos (sv_fp sv)) (a_isz a - ipc) ->
  Zlength (sf_ring (c3_s k0)) = sf_inSize (c3_s k0) + sf_outSize (c3_s k0) ->
  ex_call a (ld_w0 k0 sv ipc opc oc dl) ->
  RA_normal R = ds_inv_x DENT TABS a -> RA_return R = RA_return (ds_R_x DENT TABS BR a) ->
  semax (ds_Delta DENT TABS BR) (ld_join DENT TABS a
       (k_load k0 (fp_inpos (sv_fp sv))
          (ring_load (sv_fp sv) (sf_ring (c3_s k0)) (fp_inpos (sv_fp sv)) (a_ibs a) ipc L))
       sv ipc opc oc dl E L)
    ld_rest (overridePost FF (switch_ret_assert R)).

(* the case's statements before ld_rest *)
Definition ld_A : statement := match ds_case_load with Ssequence s _ => s | _ => Sskip end.
Definition ld_B : statement := match ds_case_load with Ssequence _ (Ssequence s _) => s | _ => Sskip end.
Definition ld_C : statement := match ds_case_load with Ssequence _ (Ssequence _ (Ssequence s _)) => s | _ => Sskip end.
Definition ld_D : statement :=
  match ds_case_load with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s _))) => s | _ => Sskip end.
Lemma ld_case_eq : ds_case_load = Ssequence ld_A (Ssequence ld_B (Ssequence ld_C (Ssequence ld_D ld_rest))).
Proof. reflexivity. Qed.

Definition ld_Gs : funspecs := [ZSTD_nextSrcSizeToDecompress_spec; ZSTD_isSkipFrame_spec; ZSTD_limitCopy_spec].

Lemma ld_ring_len : forall DENT TABS a w, isptr (sf_inBuff (c3_s (w_k w))) ->
  PROPx [] (LOCALx (ds_LI_L a w) (SEPx (ds_LI_S DENT TABS a w))) |--
  !! (Zlength (sf_ring (c3_s (w_k w))) = sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w))).
Proof.
intros DENT TABS a w Hib.
unfold ds_LI_S, ctx_rep3, ctx_body3, sgroup, sf_given, ring_rep.
rewrite if_false by (intro Hn; rewrite Hn in Hib; contradiction).
Intros. go_lowerx. entailer!.
Qed.

Lemma byte_cells_sublist : forall (l: list val) lo hi, byte_cells l -> byte_cells (sublist lo hi l).
Proof. intros. apply Forall_sublist. exact H. Qed.

Lemma byte_cells_app : forall (l1 l2: list val), byte_cells l1 -> byte_cells l2 -> byte_cells (l1 ++ l2).
Proof. intros. apply Forall_app. auto. Qed.

Lemma byte_cells_zbytes : forall (l: list Z), bytes_ok l -> byte_cells (zbytes l).
Proof.
intros l H. unfold byte_cells. apply Forall_map. eapply Forall_impl; [|exact H].
intros b Hb. exists b. unfold is_byte in Hb. auto.
Qed.

Lemma byte_cells_ring_load : forall fp ring P ibs ipc L, byte_cells ring -> bytes_ok ibs ->
  byte_cells (ring_load fp ring P ibs ipc L).
Proof.
intros fp ring P ibs ipc L Hr Hb. unfold ring_load. destruct (is_skip fp); [exact Hr|].
unfold copy_cells. apply byte_cells_app; [apply byte_cells_sublist; exact Hr|].
apply byte_cells_app; apply byte_cells_sublist; [apply byte_cells_zbytes; exact Hb|exact Hr].
Qed.

(* GP_DIFF(iend, ip) compares iend with ip first: both point into the caller's input buffer (offsets i <= n of it),
   so the comparison is defined; for an empty buffer the two are its base, weakly valid by buf_ok *)
Lemma ld_tc_eq : forall W sh n c p i Q, buf_ok W sh n p -> readable_share sh -> isptr p -> 0 <= i <= n ->
  pws_pred W * data_at sh (tarray tuchar n) c p * Q |-- denote_tc_test_eq (offset_val n p) (offset_val i p).
Proof.
intros W sh n c p i Q Hb Hr Hp Hi.
assert (Hw: forall j, 0 <= j <= n ->
          pws_pred W * data_at sh (tarray tuchar n) c p * Q |-- weak_valid_pointer (offset_val j p)).
{ intros j Hj. apply sepcon_weak_valid_pointer1.
  destruct (zlt 0 n).
  - apply sepcon_weak_valid_pointer2.
    eapply derives_trans; [apply data_at_memory_block|].
    simpl sizeof. rewrite Z.max_r by lia. rewrite Z.mul_1_l.
    apply memory_block_weak_valid_pointer; [lia|lia|apply readable_nonidentity; exact Hr].
  - assert (j = n) by lia. subst j.
    eapply derives_trans; [apply sepcon_derives; [apply derives_refl|apply data_at_data_at_]|].
    eapply derives_trans; [exact Hb|]. apply andp_left2. apply derives_refl. }
destruct p; try contradiction.
Transparent denote_tc_test_eq. unfold denote_tc_test_eq. Opaque denote_tc_test_eq.
simpl offset_val. unfold test_eq_ptrs.
pose proof (sameblock_off (Vptr b i0) n i I) as Hs. simpl offset_val in Hs.
destruct (sameblock _ _); [|contradiction].
apply andp_right; [apply (Hw n); lia|apply (Hw i); lia].
Qed.

(* in the branch iend == ip of GP_DIFF: the two offsets are equal *)
Lemma offset_val_inj : forall p i j, isptr p -> 0 <= i <= Ptrofs.max_unsigned -> 0 <= j <= Ptrofs.max_unsigned ->
  offset_val i p = offset_val j p -> i = j.
Proof.
intros p i j Hp Hi Hj H. destruct p; try contradiction. unfold offset_val in H.
apply (f_equal (fun v => match v with Vptr _ o => o | _ => Ptrofs.zero end)) in H. cbv beta iota in H. rename H into H'.
assert (Hr: Ptrofs.repr i = Ptrofs.repr j).
{ assert (E: Ptrofs.sub (Ptrofs.add i0 (Ptrofs.repr i)) i0 = Ptrofs.sub (Ptrofs.add i0 (Ptrofs.repr j)) i0)
    by (f_equal; exact H').
  rewrite !Ptrofs.sub_add_l, Ptrofs.sub_idem, !Ptrofs.add_zero_l in E. exact E. }
apply (f_equal Ptrofs.unsigned) in Hr. rewrite !Ptrofs.unsigned_repr in Hr by lia. exact Hr.
Qed.

(* the three goals of forward_if on GP_DIFF(iend, ip) = (iend == ip ? 0 : iend - ip), with the join point
   temp t (vlong (n - i)): the comparison is defined, and both arms give n - i *)
Ltac ld_gp_tc :=
  match goal with Hb: buf_ok ?W ?sh ?n ?p |- _ |-- denote_tc_test_eq (offset_val ?n ?p) (offset_val ?i ?p) =>
    eapply derives_trans; [|eapply (ld_tc_eq W sh n _ p i TT Hb); auto; rep_lia]; cancel end.
Ltac ld_gp_eq :=
  match goal with H: offset_val ?n ?p = offset_val ?i ?p |- _ =>
    assert (n = i) by (apply (offset_val_inj p n i); auto; rep_lia) end;
  forward; entailer!; unfold vlong; f_equal; f_equal; lia.
Ltac ld_gp_ne :=
  forward; [sbk|]; entailer!; rewrite sub_pp_off by (auto; rep_lia); reflexivity.

Lemma ld_pre_ok : forall (Espec: OracleKind) DENT TABS a w E R,
  dsa_ok a -> call_inv a (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) -> w_smw w = 1 ->
  sf_stage (c3_s (w_k w)) = zdss_load -> fs_expected (c3_fs (w_k w)) = vlong E -> 0 <= E < 2 ^ 32 ->
  semax (ld_DeltaG ld_Gs) (PROPx [] (LOCALx (ds_LI_L a w) (SEPx (ds_LI_S DENT TABS a w))))
    (Ssequence (Ssequence (Ssequence ld_A ld_B) ld_C) ld_D)
    (overridePost (ld_join DENT TABS a
       (k_load (w_k w) (fp_inpos (sv_fp (w_sv w)))
          (ring_load (sv_fp (w_sv w)) (sf_ring (c3_s (w_k w))) (fp_inpos (sv_fp (w_sv w))) (a_ibs a) (w_ipc w)
             (Z.min (E - fp_inpos (sv_fp (w_sv w))) (a_isz a - w_ipc w))))
       (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) E
       (Z.min (E - fp_inpos (sv_fp (w_sv w))) (a_isz a - w_ipc w))) R).
Proof.
intros Espec DENT TABS a w E0 R Ha Hinv Hsmw Hstage HE0 HE00.
apply ld_unsplit4.
destruct R as [Rn Rb Rc Rr].
unfold ld_DeltaG, ld_Gs.
destruct w as [smw k sv ipc opc oc dl]; cbn [w_k w_sv w_ipc w_opc w_oc w_dl w_smw] in *. subst smw.
destruct k as [fs tabs stable dict s par sp set]; cbn [c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set] in *.
pose proof Hinv as Hinv0.
destruct Hinv as (Hipc & Hopc & Hloc & Hpre & Hldl & Hdl & Hbdl & Hbase & Hbin & Hnfp1 & Hnfp2 & Hnfp3 & Hcore &
                  Hdd & Hstout & Hahead & Hbsm & Hmodel & Hlh & Hsah & Hexp & HTT).
unfold ds_LI_L, ds_LI_S, ctx_rep3, ctx_body3, fgroup3, sgroup, sf_given, frame_fields;
  cbn [w_k w_sv w_ipc w_opc w_oc w_dl w_smw c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set].
Intros.
match goal with H: byte_cells (sf_ring s) |- _ => rename H into Hbyc end.
match goal with H: sf_inBuff s <> nullval -> _ |- _ => rename H into H6 end.
pose proof Ha as Ha'.
destruct Ha' as (Hbo & Hbi & Hstb & Hwo & Hwi & Hwob & Hrb & Hdict & Herr & Hopos & Hosz & Hloc0 & Hipos & Hisz & Hlibs & Hbibs & Hstbuf & Hwit).
destruct (load_facts _ _ _ _ _ Hcore Hstage) as (E & fst & HE & HP & HPE & HE32 & Hfst & Hfst7 & Hskip & HEin & [ts Hts] & Hib).
cbn [c3_fs c3_tabs c3_s] in HE, HP, Hfst, HEin, Hts, Hib. rewrite HE in HE0. apply vlong_eq in HE0; [|rep_lia|rep_lia]. subst E0.
rewrite HE, HP, Hfst. subst tabs.
assert_PROP (Zlength (sf_ring s) = sf_inSize s + sf_outSize s) as Hrl0
  by (unfold ring_rep; rewrite if_false by (intro Hn; rewrite Hn in Hib; contradiction); entailer!).
unfold ld_A, ld_B, ld_C, ld_D, ds_case_load.
forward_call (a_d a, E).
forward. forward.
forward_call (a_d a, fst).
destruct (eq_dec (a_ib a) nullval) as [Hibz | Hibn].
{ (* an empty NULL input: iend = ip = NULL, so GP_DIFF(iend, ip) = 0 and nothing is loaded *)
  assert_PROP (a_isz a = 0 /\ zbytes (a_ibs a) = []) as Hisz0.
  { sep_apply (ld_mbuf_null_len (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a) Hibz). entailer!. }
  destruct Hisz0 as [Hisz0 Hzb0].
  assert (Hipc0: ipc = 0) by lia.
  ld_nulls.
  set (P := fp_inpos (sv_fp sv)) in *.
  set (L := Z.min (E - P) (a_isz a - ipc)).
  assert (Hsub: Int64.sub (Int64.repr E) (Int64.repr P) = Int64.repr (E - P))
    by (unfold Int64.sub; rewrite !Int64.unsigned_repr by rep_lia; reflexivity).
  rewrite Hsub.
  set (k0 := {| c3_fs := fs; c3_tabs := TInit (dd_ox (sv_dd sv)) ts; c3_stable := stable; c3_dict := dict; c3_s := s;
                c3_par := par; c3_sp := sp; c3_set := set |}).
  set (ring1 := ring_load (sv_fp sv) (sf_ring s) P (a_ibs a) ipc L).
  forward_if (ld_join DENT TABS a (k_load k0 P ring1) sv ipc opc oc dl E L).
  - (* a skippable frame *)
    assert (Hsk: is_skip (sv_fp sv) = true).
    { apply Hskip. destruct (fst =? ds_skipFrame) eqn:Hf; [lia|]. contradiction. }
    assert (Hr1: ring1 = sf_ring s) by (unfold ring1, ring_load; rewrite Hsk; reflexivity).
    fif_temp _t'60 (vlong (a_isz a - ipc)).
    { forward. entailer!. all: unfold vlong; f_equal; f_equal; lia. }
    { ld_neq_self. }
    fif_temp _t'61 (vlong L).
    { forward. entailer!. all: unfold vlong; f_equal; f_equal; unfold L; lia. }
    { fif_temp _t'62 (vlong (a_isz a - ipc)).
      { forward. entailer!. all: unfold vlong; f_equal; f_equal; lia. }
      { ld_neq_self. }
      forward. entailer!. all: unfold vlong; f_equal; f_equal; unfold L; lia. }
    forward.
    unfold ld_join, ds_LI_L, ds_LI_S, k_load, k0, ctx_rep3, ctx_body3, fgroup3, sgroup, sf_given, frame_fields.
    cbn [w_k w_sv w_ipc w_opc w_oc w_dl w_smw c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set c3_with_s s_load
         sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize sf_outStart sf_outEnd sf_lhSize
         sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring sf_mem sf_held sf_given].
    rewrite Hr1, HE, Hfst. ld_nulls. entailer!.
  - (* a Zstandard frame: load into inBuff *)
    assert (Hsk: is_skip (sv_fp sv) = false).
    { destruct (is_skip (sv_fp sv)) eqn:Hk; auto. exfalso.
      assert (fst = ds_skipFrame) by (apply Hskip; reflexivity). subst fst.
      first [ match goal with H: (if _ then 1 else 0) = 0 |- _ => rewrite Z.eqb_refl in H; discriminate end
            | match goal with H: Int.repr (if _ then 1 else 0) = Int.zero |- _ =>
                rewrite Z.eqb_refl in H; apply (f_equal Int.unsigned) in H;
                rewrite Int.unsigned_repr in H by rep_lia; discriminate end
            | fail 0 "skipfalse" ]. }
    specialize (HEin Hsk).
    assert (Hr1: ring1 = copy_cells (sf_ring s) P (zbytes (a_ibs a)) ipc L)
      by (unfold ring1, ring_load; rewrite Hsk; reflexivity).
    match goal with |- semax _ ?Pre _ _ => forward_loop Pre break: Pre end.
    { entailer!. }
    { forward. forward. forward_if.
      { exfalso. cond64h. lia. }
      { forward. entailer!. } }
    fif_temp _t'63 (vlong (a_isz a - ipc)).
    { forward. entailer!. all: unfold vlong; f_equal; f_equal; lia. }
    { ld_neq_self. }
    forward. forward.
    unfold ring_rep. rewrite if_false by (intro Hn; rewrite Hn in Hib; contradiction).
    Intros.
    match goal with H: Zlength (sf_ring s) = _ |- _ => rename H into Hrl end.
    assert (Hlz: Zlength (zbytes (a_ibs a)) = a_isz a) by list_solve.
    sep_apply (tarray_len Ews _ (sf_ring s) (sf_inBuff s) Hrl).
    (* ZSTD_limitCopy(inBuff + inPos, toLoad, NULL, 0): the source is the empty NULL input *)
    assert (Hinb: sf_inBuff s <> nullval) by (intro Hn; rewrite Hn in Hib; contradiction).
    rewrite <- (ld_mbuf_ne Ews _ _ (sf_inBuff s) Hinb).
    assert (Emb: mbuf (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a) =
                 mbuf (a_shb a) (Zlength (zbytes (a_ibs a))) (zbytes (a_ibs a)) (a_ib a)) by (rewrite Hlz; reflexivity).
    rewrite Emb.
    forward_call (Ews, sf_inBuff s, sf_ring s, P, E - P, a_shb a, a_ib a, zbytes (a_ibs a), ipc, a_isz a - ipc).
    { rewrite if_false by assumption. rewrite Hibz, if_true by reflexivity. entailer!.
      simpl. destruct (sf_inBuff s); try contradiction. simpl.
      change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
      unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
    (* the copied input bytes are defined *)
    all: try (split; [first [intros Hx; contradiction | intros _; exact Hipc0] |]).
    all: try (split; [first [intros Hx; contradiction | intros _; exact Hipc0] |]).
    all: try (apply byte_cells_sublist, byte_cells_zbytes; exact Hbibs).
    rewrite (ld_mbuf_ne _ _ _ _ Hinb), <- Emb.
    forward.
    unfold ld_join, ds_LI_L, ds_LI_S, k_load, k0, ctx_rep3, ctx_body3, fgroup3, sgroup, sf_given, frame_fields, ring_rep.
    cbn [w_k w_sv w_ipc w_opc w_oc w_dl w_smw c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set c3_with_s s_load
         sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize sf_outStart sf_outEnd sf_lhSize
         sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring sf_mem sf_held sf_given].
    rewrite if_false by (intro Hn; rewrite Hn in Hib; contradiction).
    rewrite Hr1, HE, Hfst. ld_nulls.
    assert (Hlc: Zlength (copy_cells (sf_ring s) P (zbytes (a_ibs a)) ipc L) = sf_inSize s + sf_outSize s)
      by (rewrite Zlength_copy_cells; unfold L; lia).
    assert (Hbyc1: byte_cells (copy_cells (sf_ring s) P (zbytes (a_ibs a)) ipc L))
      by (rewrite <- Hr1; unfold ring1; apply byte_cells_ring_load; [exact Hbyc|exact Hbibs]).
    rewrite Hrl. entailer!.
}
(* the input is an array: the pointers into it are offsets *)
ld_ptrs.
assert_PROP (isptr (a_ib a)) as Hibp by entailer!.
set (P := fp_inpos (sv_fp sv)) in *.
set (L := Z.min (E - P) (a_isz a - ipc)).
assert (Hsub: Int64.sub (Int64.repr E) (Int64.repr P) = Int64.repr (E - P))
  by (unfold Int64.sub; rewrite !Int64.unsigned_repr by rep_lia; reflexivity).
rewrite Hsub.
set (k0 := {| c3_fs := fs; c3_tabs := TInit (dd_ox (sv_dd sv)) ts; c3_stable := stable; c3_dict := dict; c3_s := s;
              c3_par := par; c3_sp := sp; c3_set := set |}).
set (ring1 := ring_load (sv_fp sv) (sf_ring s) P (a_ibs a) ipc L).
forward_if (ld_join DENT TABS a (k_load k0 P ring1) sv ipc opc oc dl E L).
- (* a skippable frame *)
  assert (Hsk: is_skip (sv_fp sv) = true).
  { apply Hskip. destruct (fst =? ds_skipFrame) eqn:Hf; [lia|]. contradiction. }
  assert (Hr1: ring1 = sf_ring s) by (unfold ring1, ring_load; rewrite Hsk; reflexivity).
  fif_temp _t'60 (vlong (a_isz a - ipc)).
  { ld_gp_tc. }
  { ld_gp_eq. }
  { ld_gp_ne. }
  fif_temp _t'61 (vlong L).
  { forward. entailer!. unfold L; rewrite Z.min_l by lia; auto. }
  { fif_temp _t'62 (vlong (a_isz a - ipc)).
    { ld_gp_tc. }
    { ld_gp_eq. }
    { ld_gp_ne. }
    forward. entailer!. unfold L; rewrite Z.min_r by lia. reflexivity. }
  forward.
  unfold ld_join, ds_LI_L, ds_LI_S, k_load, k0, ctx_rep3, ctx_body3, fgroup3, sgroup, sf_given, frame_fields.
  cbn [w_k w_sv w_ipc w_opc w_oc w_dl w_smw c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set c3_with_s s_load
       sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize sf_outStart sf_outEnd sf_lhSize
       sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring sf_mem sf_held sf_given].
  rewrite Hr1, HE, Hfst. ld_ptrs. entailer!.
- (* a Zstandard frame: load into inBuff *)
  assert (Hsk: is_skip (sv_fp sv) = false).
  { destruct (is_skip (sv_fp sv)) eqn:Hk; auto. exfalso.
    assert (fst = ds_skipFrame) by (apply Hskip; reflexivity). subst fst.
    first [ match goal with H: (if _ then 1 else 0) = 0 |- _ => rewrite Z.eqb_refl in H; discriminate end
          | match goal with H: Int.repr (if _ then 1 else 0) = Int.zero |- _ =>
              rewrite Z.eqb_refl in H; apply (f_equal Int.unsigned) in H;
              rewrite Int.unsigned_repr in H by rep_lia; discriminate end
          | fail 0 "skipfalse" ]. }
  specialize (HEin Hsk).
  assert (Hr1: ring1 = copy_cells (sf_ring s) P (zbytes (a_ibs a)) ipc L)
    by (unfold ring1, ring_load; rewrite Hsk; reflexivity).
  match goal with |- semax _ ?Pre _ _ => forward_loop Pre break: Pre end.
  { entailer!. }
  { forward. forward. forward_if.
    { exfalso. cond64h. lia. }
    { forward. entailer!. } }
  fif_temp _t'63 (vlong (a_isz a - ipc)).
  { ld_gp_tc. }
  { ld_gp_eq. }
  { ld_gp_ne. }
  forward. forward.
  unfold ring_rep. rewrite if_false by (intro Hn; rewrite Hn in Hib; contradiction).
  Intros.
  match goal with H: Zlength (sf_ring s) = _ |- _ => rename H into Hrl end.
  assert (Hlz: Zlength (zbytes (a_ibs a)) = a_isz a) by list_solve.
  sep_apply (tarray_len Ews _ (sf_ring s) (sf_inBuff s) Hrl).
  sep_apply (tarray_len (a_shb a) _ (zbytes (a_ibs a)) (a_ib a) Hlz).
  (* ZSTD_limitCopy takes its buffers as mbuf: here both are arrays *)
  assert (Hinb: sf_inBuff s <> nullval) by (intro Hn; rewrite Hn in Hib; contradiction).
  rewrite <- (ld_mbuf_ne Ews _ _ (sf_inBuff s) Hinb), <- (ld_mbuf_ne (a_shb a) _ _ (a_ib a) Hibn).
  forward_call (Ews, sf_inBuff s, sf_ring s, P, E - P, a_shb a, a_ib a, zbytes (a_ibs a), ipc, a_isz a - ipc).
  { rewrite !if_false by assumption. entailer!.
    simpl. destruct (sf_inBuff s); try contradiction. simpl.
    change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
    unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
  (* the copied input bytes are defined *)
  all: try (split; [intros Hx; contradiction |]).
  all: try (split; [intros Hx; contradiction |]).
  all: try (apply byte_cells_sublist, byte_cells_zbytes; exact Hbibs).
  rewrite (ld_mbuf_ne _ _ _ _ Hinb), (ld_mbuf_ne _ _ _ _ Hibn).
  forward.
  unfold ld_join, ds_LI_L, ds_LI_S, k_load, k0, ctx_rep3, ctx_body3, fgroup3, sgroup, sf_given, frame_fields, ring_rep.
  cbn [w_k w_sv w_ipc w_opc w_oc w_dl w_smw c3_fs c3_tabs c3_stable c3_dict c3_s c3_par c3_sp c3_set c3_with_s s_load
       sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize sf_outStart sf_outEnd sf_lhSize
       sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring sf_mem sf_held sf_given].
  rewrite if_false by (intro Hn; rewrite Hn in Hib; contradiction).
  rewrite Hr1, HE, Hfst. ld_ptrs.
  assert (Hlc: Zlength (copy_cells (sf_ring s) P (zbytes (a_ibs a)) ipc L) = sf_inSize s + sf_outSize s)
    by (rewrite Zlength_copy_cells; unfold L; lia).
  sep_apply (tarray_len' (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a) Hlz).
  assert (Hbyc1: byte_cells (copy_cells (sf_ring s) P (zbytes (a_ibs a)) ipc L))
    by (rewrite <- Hr1; unfold ring1; apply byte_cells_ring_load; [exact Hbyc|exact Hbibs]).
  rewrite Hrl. entailer!.
Qed.


Lemma seg_load_top : P_ld_rest -> seg_case_x 3.
Proof.
intros Hrest Espec DENT TABS BR a w R HD HT Ha Hinv Hsmw Hext Hstage HRn HRr Hstart Hentry Hun Hx.
assert (Hx0: ex_call a (ld_w0 (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w)))
  by (destruct w; cbn in Hsmw |- *; subst; exact Hx).
pose proof Hinv as Hinv0.
destruct Hinv0 as (_&_&_&_&_&_&_&_&_&_&_&_&Hcore&_).
destruct (load_facts _ _ _ _ _ Hcore Hstage) as (E & fst & HE & HP & HPE & HE32 & _ & _ & _ & _ & _ & Hib).
assert_PROP (Zlength (sf_ring (c3_s (w_k w))) = sf_inSize (c3_s (w_k w)) + sf_outSize (c3_s (w_k w))) as Hrl0.
{ apply andp_left2. apply ld_ring_len. exact Hib. }
unfold ds_tail. simpl seq_of_labeled_statement.
rewrite ld_case_eq.
eapply semax_seq; [|apply semax_ff].
eapply ld_split4.
{ apply (ld_Delta_lift DENT TABS BR ld_Gs); [intros sp Hsp; unfold ld_Gs in Hsp; simpl in Hsp;
    repeat (destruct Hsp as [<-|Hsp]; [ld_in_tac|]); destruct Hsp|].
  apply (ld_pre_ok Espec DENT TABS a w E); auto; lia. }
apply (Hrest Espec DENT TABS BR a (w_k w) (w_sv w) (w_ipc w) (w_opc w) (w_oc w) (w_dl w) E _ R HD HT Ha Hstart Hinv Hun
         Hstage HE ltac:(lia) eq_refl Hrl0 Hx0 HRn HRr).
Qed.

End CM_L3VTop_1.
