(* FS3 streaming: the epilogue's head (positions, expectedOutBuffer, the no-progress guard): its
   pieces (statements, intermediate assertions, tactics); port of v2 src/proof/dec/FS/StreamSeg_epi.v.  *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main Zstd.proof.dec.v3.FS.stream.epi.E3Defs Zstd.proof.dec.v3.FS.stream.epi.E3Vst Zstd.proof.dec.v3.FS.stream.epi.E3T0.
Require Export Zstd.proof.dec.v3.FS.stream.epi.E3Dsub.
Local Open Scope logic.

Section CM_E3H0_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


Lemma epi_off_inj : forall p i j, isptr p -> 0 <= i <= 2 ^ 30 -> 0 <= j <= 2 ^ 30 ->
  offset_val i p = offset_val j p -> i = j.
Proof.
intros p i j Hp Hi Hj E.
pose proof (epi_cmp_eq p i j Hp Hi Hj) as C. rewrite E in C.
rewrite (epi_cmp_eq p j j Hp Hj Hj), Z.eqb_refl in C.
destruct (Z.eqb_spec i j); auto. discriminate.
Qed.

(* a pointer into a buffer moved by an offset below 2^64 is the base only for the offset 0 *)
Lemma epi_off_self : forall p i, offset_val i p = p -> isptr p -> 0 <= i < 2 ^ 64 -> i = 0.
Proof.
intros p i E Hp Hi. destruct p as [| | | | |b o]; try contradiction.
simpl in E. inversion E as [E1].
assert (E2: Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr i)) = Ptrofs.unsigned o) by (rewrite E1; reflexivity).
rewrite Ptrofs.add_unsigned, Ptrofs.unsigned_repr_eq, Ptrofs.unsigned_repr_eq in E2.
pose proof (Ptrofs.unsigned_range o).
set (u := Ptrofs.unsigned o) in *. set (M := Ptrofs.modulus) in *.
assert (HM: M = 2 ^ 64) by reflexivity. rewrite HM in *.
pose proof (Z.div_mod (u + i mod 2 ^ 64) (2 ^ 64) ltac:(lia)).
pose proof (Z.mod_pos_bound (u + i mod 2 ^ 64) (2 ^ 64) ltac:(lia)).
rewrite (Z.mod_small i) in * by lia.
lia.
Qed.

Lemma semax_dowhile0 : forall {CS: compspecs} {Espec: OracleKind} Delta P c R,
  semax Delta P c R -> semax Delta P (Ssequence (Sloop Sskip Sbreak) c) R.
Proof.
intros CS Espec Delta P c R H.
apply semax_seq with P; [| exact H].
destruct R as [Rn Rb Rc Rr]; simpl.
apply semax_loop with (Q' := P).
- eapply semax_post_flipped; [apply semax_skip | ..]; simpl; intros; try apply andp_left2; auto;
    try apply FF_left.
- eapply semax_pre; [| apply semax_break]. simpl. intros; apply andp_left2; auto.
Qed.

Lemma semax_dowhile0_gen : forall {CS: compspecs} {Espec: OracleKind} Delta P c R,
  semax Delta P c (loop1_ret_assert (RA_normal R) R) -> semax Delta P (Sloop c Sbreak) R.
Proof.
intros CS Espec Delta P c R H.
apply semax_loop with (Q' := RA_normal R); auto.
eapply semax_pre; [| apply semax_break]. destruct R; simpl; intros; apply andp_left2; auto.
Qed.

(* what the head needs: the two no-progress errors, the tail after the guard *)
Lemma epi_split : forall {CS: compspecs} {Espec: OracleKind} Delta P S1 S2 S3 S4 T Q R,
  semax Delta P (Ssequence S1 (Ssequence S2 (Ssequence S3 S4))) (overridePost Q R) ->
  semax Delta Q T R ->
  semax Delta P (Ssequence S1 (Ssequence S2 (Ssequence S3 (Ssequence S4 T)))) R.
Proof.
intros CS Espec Delta P S1 S2 S3 S4 T Q R H1 H2.
apply (semax_unfold_Ssequence (Ssequence (Ssequence S1 (Ssequence S2 (Ssequence S3 S4))) T)).
- simpl. rewrite <- !app_assoc. reflexivity.
- eapply semax_seq; eauto.
Qed.

Lemma epi_neg_repr : forall e, Vlong (Int64.repr (- e)) = Vlong (Int64.repr (2 ^ 64 - e)).
Proof.
intros e. f_equal. apply Int64.eqm_samerepr. unfold Int64.eqm, Zbits.eqmod. exists (-1).
change Int64.modulus with (2 ^ 64). lia.
Qed.

(* a piece that only falls through, in a sequence *)
Lemma epi_normal_over : forall {Espec: OracleKind} {cs: compspecs} Delta P c Q R,
  semax Delta P c (normal_ret_assert Q) -> semax Delta P c (overridePost Q R).
Proof.
intros Espec cs Delta P c Q R H.
eapply semax_post; [..|exact H]; destruct R; simpl; intros; try (apply andp_left2; apply derives_refl);
  apply andp_left2; apply FF_left.
Qed.

(* ---------- pointers into a buffer that may be NULL (C3) ---------- *)

(* the base of a buffer as mbuf gives it: NULL with no bytes, or a pointer *)
Definition buf_base (p: val) (n: Z) (c: list val) : Prop := (p = nullval /\ n = 0 /\ c = []) \/ isptr p.

Lemma buf_base_or : forall p n c, buf_base p n c -> p = nullval \/ isptr p.
Proof. unfold buf_base. tauto. Qed.

Lemma optr_tc_val : forall k p n c, buf_base p n c -> tc_val (tptr tschar) (optr k p).
Proof.
intros k p n c [(E & _)|P].
- rewrite E, optr_null. reflexivity.
- rewrite optr_ptr by (intros E; rewrite E in P; contradiction). destruct p; try contradiction. exact I.
Qed.

(* equal pointers into one buffer are equal offsets *)
Lemma optr_inj_buf : forall p n c i j, buf_base p n c -> 0 <= i <= n -> 0 <= j <= n -> n <= 2 ^ 63 - 1 ->
  optr i p = optr j p -> i = j.
Proof.
intros p n c i j Hb Hi Hj Hn E.
apply (optr_inj p i j); auto; try lia.
- apply (buf_base_or p n c Hb).
- intros Ep. destruct Hb as [(_ & En & _)|P]; [lia | rewrite Ep in P; contradiction].
Qed.

(* different pointers into one buffer: its base is a pointer *)
Lemma optr_ne_isptr : forall p n c i j, buf_base p n c -> optr i p <> optr j p -> isptr p.
Proof.
intros p n c i j [(E & _)|P] H; auto. exfalso. apply H. rewrite E, !optr_null. reflexivity.
Qed.

(* the value of a pointer test `x == y` for two pointers into one buffer *)
Lemma optr_cmp_eq : forall p n c i j, buf_base p n c -> 0 <= i <= n -> 0 <= j <= n -> n <= 2 ^ 63 - 1 ->
  force_val (sem_cmp_pp Ceq (optr i p) (optr j p)) = Val.of_bool (i =? j).
Proof.
intros p n c i j [(E & En & _)|Hp] Hi Hj Hn.
- subst p. rewrite !optr_null. replace i with 0 by lia. replace j with 0 by lia. reflexivity.
- rewrite !optr_ptr by (intros E; rewrite E in Hp; contradiction).
  destruct p as [| | | | |b o]; try contradiction.
  unfold sem_cmp_pp, offset_val; simpl.
  unfold Val.cmplu_bool; simpl.
  destruct (eq_block b b) as [_|E]; [|congruence]. simpl.
  unfold Ptrofs.eq. rewrite !(Ptrofs.add_commut o).
  destruct (Z.eq_dec i j) as [->|Hne]; [rewrite zeq_true, Z.eqb_refl; reflexivity|].
  rewrite (proj2 (Z.eqb_neq i j) Hne).
  rewrite zeq_false; [reflexivity|].
  intro E. apply Hne.
  pose proof (Ptrofs.unsigned_range o).
  rewrite !Ptrofs.add_unsigned in E.
  rewrite (Ptrofs.unsigned_repr i), (Ptrofs.unsigned_repr j) in E by rep_lia.
  rewrite !Ptrofs.unsigned_repr_eq in E.
  set (u := Ptrofs.unsigned o) in *. set (M := Ptrofs.modulus) in *.
  assert (HM: M = 2 ^ 64) by reflexivity. rewrite HM in *.
  pose proof (Z.div_mod (i + u) (2 ^ 64) ltac:(lia)). pose proof (Z.mod_pos_bound (i + u) (2 ^ 64) ltac:(lia)).
  pose proof (Z.div_mod (j + u) (2 ^ 64) ltac:(lia)). pose proof (Z.mod_pos_bound (j + u) (2 ^ 64) ltac:(lia)).
  lia.
Qed.

(* the pointer tests of the head: the type check of `x == y` for two pointers into one buffer *)
Lemma epi_tc_eq_buf : forall (W: list ptr_witness) sh n (c: list val) p (R: mpred) i j,
  buf_ok W sh n p -> readable_share sh -> buf_base p n c -> 0 <= i <= n -> 0 <= j <= n ->
  (pws_pred W * mbuf sh n c p * R |-- denote_tc_test_eq (optr i p) (optr j p))%logic.
Proof.
intros W sh n c p R i j Hb Hr Hp Hi Hj.
apply epi_tc_test_eq_o; [apply (buf_base_or p n c Hp) | apply epi_wvp_mbuf; auto | apply epi_wvp_mbuf; auto].
Qed.

(* ---------- the pieces of the head ---------- *)

Definition ds_h1 : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in match s with Ssequence ?x _ => exact x end).
Definition ds_h2 : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in
        match s with Ssequence _ (Ssequence ?x _) => exact x end).
Definition ds_h3 : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in
        match s with Ssequence _ (Ssequence _ (Ssequence ?x _)) => exact x end).
Definition ds_h62 : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in
        match s with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence ?x _) _))) => exact x end).
Definition ds_hnp : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in
        match s with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence _ ?x) _))) => exact x end).
Definition ds_np : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in
        match s with context [Sifthenelse (Etempvar _t'74 tint) ?x _] => exact x end).
Definition ds_errs : statement :=
  ltac:(let s := eval cbv delta [ds_epilogue] in ds_epilogue in
        match s with context [Sifthenelse (Ebinop Oge (Etempvar _t'87 tint) (Econst_int (Int.repr 16) tint) tint) ?x Sskip] =>
          exact x end).
Definition ds_l1 : statement :=
  ltac:(let s := eval cbv delta [ds_errs] in ds_errs in match s with Ssequence ?x _ => exact x end).
Definition ds_l2 : statement :=
  ltac:(let s := eval cbv delta [ds_errs] in ds_errs in match s with Ssequence _ ?x => exact x end).

Lemma ds_epilogue_eq : ds_epilogue = Ssequence ds_h1 (Ssequence ds_h2 (Ssequence ds_h3 (Ssequence
  (Ssequence ds_h62 ds_hnp) ds_epi_tail))).
Proof. reflexivity. Qed.

(* the state of the head: the context k, input->pos = ip0, output->pos = op0, op = opc; the buffers may be NULL
   when empty (mbuf, optr) *)
Definition hS DENT TABS (a: dsa) (k: cst3) (ip0 op0 opc: Z) (oc1: list val) : list mpred :=
  [data_at Tsh (tptr tschar) (optr opc (a_ob a)) (a_vop a); pws_pred (a_W a); mem_mgr (a_gv a);
   zstd_globals (a_gv a); ctx_rep3 DENT TABS (a_gv a) (a_d a) k;
   dict_res (DD3x DENT) (a_gv a) Ews (dc_dict (a_st a));
   set_res (DD3x DENT) (a_gv a) Ews (dc_set (a_st a)) (dc_dict (a_st a));
   data_at (a_sho a) t_outBuffer (a_obf a, (vlong (a_osz a), vlong op0)) (a_outp a);
   data_at (a_shi a) t_inBuffer (a_ibf a, (vlong (a_isz a), vlong ip0)) (a_inp a);
   mbuf (a_shob a) (a_osz a) oc1 (a_ob a);
   mbuf (a_shb a) (a_isz a) (zbytes (a_ibs a)) (a_ib a)].

Definition hpre DENT TABS (a: dsa) (k: cst3) (ipc ip0 op0 opc: Z) (oc1: list val) (tl: list localdef)
    : environ -> mpred :=
  PROPx [] (LOCALx (tl ++ epi_L a ipc) (SEPx (hS DENT TABS a k ip0 op0 opc oc1))).

(* between the guard and the tail *)
Definition emid DENT TABS (a: dsa) (k: cst3) (ipc opc: Z) (oc1: list val) : environ -> mpred :=
  EX n: Z, PROPx [tail_ok a (k_nfp a k opc n) ipc opc oc1]
    (LOCALx (epi_L a ipc) (SEPx (epi_S DENT TABS a (k_nfp a k opc n) ipc opc oc1))).

End CM_E3H0_1.

Ltac epi_to_emid n Ht :=
  unfold emid; Exists n;
  unfold epi_S, epi_L, k_nfp, epi_ev; rewrite ctx_rep_epi; unfold sg_seven; rewrite epi_rest_epi; unfold k_epi, sf_epi;
  cbn [c3_fs c3_s c3_tabs c3_stable c3_dict c3_par c3_sp c3_set c3_with_s sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize
       sf_outStart sf_outEnd sf_lhSize sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring];
  pose proof Ht; entailer!.

(* the start of a piece: the context split, its updated fields normalised *)
Ltac epi_hstart :=
  unfold hpre, hS, epi_L; cbn [app];
  unfold ds_Delta, epi_Delta0, epi_Delta1, ds_R_x, ds_post_x; abbreviate_semax;
  rewrite ctx_rep_epi; unfold sg_seven; unfold k_nfp, epi_ev; rewrite ?epi_rest_epi; unfold k_epi, sf_epi;
  cbn [c3_fs c3_s c3_tabs c3_stable c3_dict c3_par c3_sp c3_set c3_with_s sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize
       sf_outStart sf_outEnd sf_lhSize sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring]; Intros.

(* the end of a piece: fold the context into the next assertion *)
Ltac epi_hend :=
  unfold hpre, hS, epi_L; cbn [app];
  rewrite ctx_rep_epi; unfold sg_seven; unfold k_nfp, epi_ev; rewrite ?epi_rest_epi; unfold k_epi, sf_epi;
  cbn [c3_fs c3_s c3_tabs c3_stable c3_dict c3_par c3_sp c3_set c3_with_s sf_stage sf_inBuff sf_inSize sf_inPos sf_outBuff sf_outSize
       sf_outStart sf_outEnd sf_lhSize sf_hostage sf_nfp sf_expOut sf_hbuf sf_over sf_ring]; entailer!.

(* pieces that never touch the context's fields keep it folded (much cheaper) *)
Ltac epi_fstart :=
  unfold hpre, hS, epi_L; cbn [app]; unfold ds_Delta, epi_Delta0, epi_Delta1, ds_R_x, ds_post_x; abbreviate_semax.

(* the base of a buffer, from its mbuf in the current SEP *)
Ltac epi_buf_base sh n c p H :=
  assert_PROP (buf_base p n c) as H by (sep_apply (mbuf_cases sh n c p); entailer!).

(* the type check of a pointer test, the buffer's mbuf in the current SEP *)
Ltac epi_tc_eq W sh c p :=
  match goal with |- context [mbuf sh ?n c p] =>
    eapply derives_trans; [| apply (epi_tc_eq_buf W sh n c p TT); auto; lia]; cancel end.
