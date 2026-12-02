(* FS3 streaming, case zdss_loadHeader: the facts behind GP_DIFF(a, b) = (a == b ? 0 : a - b) on two points of one
   caller buffer.  Patch 1 computes every pointer difference of ZSTD_decompressStream this way (NULL - NULL is
   undefined in CompCert), so each use is an if on pointer equality: its test needs both points weakly valid
   (R3Base.tc_test_eq_same, R3Base.wvp_buf), its then-branch knows that the two offsets are equal, its else-branch
   subtracts. *)
Require Export Zstd.proof.dec.v3.FS.stream.lh.LH3Stmts.
Require Export Zstd.proof.dec.v3.FS.stream.read.R3Base.
Local Open Scope logic.

(* two points of one block are equal exactly when their offsets are *)
Lemma lh_off_eq : forall p i j, isptr p -> 0 <= i <= Ptrofs.max_unsigned -> 0 <= j <= Ptrofs.max_unsigned ->
  offset_val i p = offset_val j p -> i = j.
Proof.
intros p i j Hp Hi Hj E. destruct p; try contradiction. simpl in E.
assert (H: Ptrofs.sub (Ptrofs.add i0 (Ptrofs.repr i)) i0 = Ptrofs.sub (Ptrofs.add i0 (Ptrofs.repr j)) i0) by congruence.
rewrite !Ptrofs.sub_add_l, Ptrofs.sub_idem, !Ptrofs.add_zero_l in H.
apply (f_equal Ptrofs.unsigned) in H. rewrite !Ptrofs.unsigned_repr in H by lia. exact H.
Qed.

(* the Clight value of a pointer comparison of two points of one block *)
Lemma lh_cmp_eq_off : forall p i j, isptr p -> 0 <= i <= Ptrofs.max_unsigned -> 0 <= j <= Ptrofs.max_unsigned ->
  sem_cmp_pp Ceq (offset_val i p) (offset_val j p) = Some (bool2val (i =? j)).
Proof.
intros p i j Hp Hi Hj. destruct p; try contradiction.
unfold sem_cmp_pp. simpl. destruct (eq_block b b) as [_ | Hb]; [| congruence]. simpl. f_equal. f_equal.
unfold Ptrofs.eq. destruct (Z.eqb_spec i j) as [-> | Hne].
- rewrite zeq_true. reflexivity.
- destruct (zeq _ _) as [E | _]; [| reflexivity].
  exfalso. apply Hne. apply (lh_off_eq (Vptr b i0) i j); auto. simpl. f_equal.
  rewrite <- (Ptrofs.repr_unsigned (Ptrofs.add i0 (Ptrofs.repr i))), E. apply Ptrofs.repr_unsigned.
Qed.

(* the test of GP_DIFF on two points i, j of a caller's buffer of n bytes is defined *)
Lemma lh_tc_eq_buf : forall (W: list ptr_witness) sh n (c: list val) p (P: mpred) i j,
  buf_ok W sh n p -> readable_share sh -> 0 <= i <= n -> 0 <= j <= n -> isptr p ->
  (P |-- pws_pred W * data_at sh (tarray tuchar n) c p * TT) ->
  P |-- denote_tc_test_eq (offset_val i p) (offset_val j p).
Proof.
intros W sh n c p P i j Hb Hr Hi Hj Hp HP.
apply tc_test_eq_same; auto; (eapply derives_trans; [exact HP | apply wvp_buf; auto]).
Qed.

(* the else-branch's value: the difference of two points of one block, as a long *)
Lemma sub_pp_tschar_any : forall p i j, isptr p -> 0 <= j <= i -> i <= 2 ^ 63 - 1 ->
  force_val (sem_sub_pp tschar (offset_val i p) (offset_val j p)) = Vlong (Int64.repr (i - j)).
Proof.
intros p i j Hp Hj Hi. destruct p; try contradiction.
unfold sem_sub_pp; simpl. rewrite if_true by auto. simpl. f_equal.
rewrite !(Ptrofs.add_commut i0), Ptrofs.sub_shifted. rewrite Ptrofs.divs_one by reflexivity.
unfold Vptrofs, Ptrofs.sub. rewrite !Ptrofs.unsigned_repr by rep_lia. simpl.
unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma lh_sameblock_off : forall p i j, isptr p -> sameblock (offset_val i p) (offset_val j p) = true.
Proof.
intros p i j Hp. destruct p; try contradiction. unfold sameblock; simpl. destruct (peq b b); [reflexivity | congruence].
Qed.

(* t = GP_DIFF(p + i, p + j) for two points of a caller's buffer (W, sh, n, p) with j <= i: the if on pointer
   equality, both branches giving the temporary t the value i - j.  unf makes the branches' postcondition (the
   segment's, overridden by forward_if) concrete. *)
Ltac lh_post_open :=
  match goal with P := @abbreviate ret_assert _ |- _ => subst P; unfold abbreviate end.

Ltac lh_gp_diff t W sh n p i j unf :=
  forward_if (temp t (Vlong (Int64.repr (i - j))));
  [ eapply (lh_tc_eq_buf W sh n); [eassumption | first [assumption | apply writable_readable_share; assumption | auto with share] | lia | lia | assumption | cancel]
  | match goal with H: offset_val i p = offset_val j p |- _ =>
      apply lh_off_eq in H; [| assumption | rep_lia | rep_lia] end;
    lh_post_open; unf; cbv beta iota; cbn [RA_normal];
    forward; entailer!; try (f_equal; f_equal; lia)
  | lh_post_open; unf; cbv beta iota; cbn [RA_normal];
    repeat forward; entailer!; try apply prop_right; try (unfold is_true; rewrite lh_sameblock_off by assumption; exact I);
    try (rewrite sub_pp_tschar_any by (auto; rep_lia); reflexivity)
  | ].

(* ---------- the same on a buffer that may be NULL when it is empty (C3: no ZSTD_emptyBuffer) ----------
   S3Main states the stream's buffers as Spec_api6.mbuf and the pointers into them as S3Main.optr: NULL at a NULL
   base.  GP_DIFF of two such pointers is 0 at a NULL base (both NULL, the buffer has no byte), and as above
   otherwise. *)

(* a buffer that may be NULL: NULL with no byte, or a pointer *)
Lemma lh_mbuf_cases : forall sh n (c: list val) p,
  mbuf sh n c p |-- !! ((p = nullval /\ n = 0) \/ isptr p).
Proof.
intros sh n c p. unfold mbuf. destruct (eq_dec p nullval) as [E|E].
- Intros. apply prop_right. left. tauto.
- assert_PROP (isptr p) as Hp by entailer!. apply prop_right. right. exact Hp.
Qed.

Lemma lh_mbuf_ptr : forall sh n (c: list val) p, p <> nullval -> mbuf sh n c p = data_at sh (tarray tuchar n) c p.
Proof. intros sh n c p Hp. unfold mbuf. rewrite if_false by auto. reflexivity. Qed.

Lemma lh_mbuf_pos : forall p n, ((p = nullval /\ n = 0) \/ isptr p) -> 0 < n -> p <> nullval.
Proof. intros p n [[-> ->]|Hp] Hn; [lia | intros ->; exact Hp]. Qed.

Lemma lh_isptr_ne : forall p, isptr p -> p <> nullval.
Proof. intros p Hp ->; exact Hp. Qed.

(* two points of a buffer that may be NULL are equal exactly when their offsets are *)
Lemma lh_optr_eq : forall p n i j, ((p = nullval /\ n = 0) \/ isptr p) ->
  0 <= i <= n -> 0 <= j <= n -> n <= Ptrofs.max_unsigned -> optr i p = optr j p -> i = j.
Proof.
intros p n i j [[-> ->]|Hp] Hi Hj Hn E; [lia |].
rewrite !optr_ptr in E by (apply lh_isptr_ne; exact Hp). apply lh_off_eq in E; auto; lia.
Qed.

Lemma lh_optr_ne_ptr : forall p i j, optr i p <> optr j p -> p <> nullval.
Proof. intros p i j E ->. rewrite !optr_null in E. apply E; reflexivity. Qed.

Lemma lh_tc_eq_null (P: mpred) : P |-- denote_tc_test_eq nullval nullval.
Proof.
Transparent denote_tc_test_eq. unfold denote_tc_test_eq, nullval. simpl.
apply andp_right; apply prop_right; auto.
Opaque denote_tc_test_eq.
Qed.

(* the test of GP_DIFF on two points i, j of a caller's buffer of n bytes that may be NULL is defined *)
Lemma lh_tc_eq_mbuf : forall (W: list ptr_witness) sh n (c: list val) p (P: mpred) i j,
  buf_ok W sh n p -> readable_share sh -> 0 <= i <= n -> 0 <= j <= n ->
  (P |-- pws_pred W * mbuf sh n c p * TT) ->
  P |-- denote_tc_test_eq (optr i p) (optr j p).
Proof.
intros W sh n c p P i j Hb Hr Hi Hj HP.
destruct (eq_dec p nullval) as [->|Hn].
- rewrite !optr_null. apply lh_tc_eq_null.
- rewrite !optr_ptr by auto. rewrite (lh_mbuf_ptr sh n c p Hn) in HP.
  apply derives_trans with (!! isptr p && P).
  { apply andp_right; [| apply derives_refl]. eapply derives_trans; [exact HP |]. entailer!. }
  apply derives_extract_prop. intro Hp.
  eapply (lh_tc_eq_buf W sh n c p P i j); auto.
Qed.

Lemma lh_sub_pp_optr : forall p i j, isptr p -> 0 <= j <= i -> i <= 2 ^ 63 - 1 ->
  force_val (sem_sub_pp tschar (optr i p) (optr j p)) = Vlong (Int64.repr (i - j)).
Proof. intros p i j Hp Hj Hi. rewrite !optr_ptr by (apply lh_isptr_ne; exact Hp). apply sub_pp_tschar_any; auto. Qed.

Lemma lh_sameblock_optr : forall p i j, isptr p -> sameblock (optr i p) (optr j p) = true.
Proof. intros p i j Hp. rewrite !optr_ptr by (apply lh_isptr_ne; exact Hp). apply lh_sameblock_off; auto. Qed.

Lemma lh_isptr_optr : forall p i, isptr p -> isptr (optr i p).
Proof. intros p i Hp. rewrite optr_ptr by (apply lh_isptr_ne; exact Hp). destruct p; try contradiction; exact I. Qed.

Lemma lh_ne_isptr : forall p n, ((p = nullval /\ n = 0) \/ isptr p) -> p <> nullval -> isptr p.
Proof. intros p n [[-> _]|Hp] Hn; [contradiction | exact Hp]. Qed.

(* t = GP_DIFF(optr i p, optr j p) on a caller's buffer (W, sh, n, c, p) that may be NULL, with j <= i; needs the
   fact (p = nullval /\ n = 0) \/ isptr p (lh_mbuf_cases) as a hypothesis *)
Ltac lh_gp_diffo t W sh n c p i j unf :=
  let Hc := fresh "Hc" in
  match goal with H: (p = nullval /\ n = 0) \/ isptr p |- _ => pose proof H as Hc end;
  forward_if (temp t (Vlong (Int64.repr (i - j))));
  [ eapply (lh_tc_eq_mbuf W sh n c); [eassumption | first [assumption | apply writable_readable_share; assumption | auto with share] | lia | lia | cancel]
  | match goal with H: optr i p = optr j p |- _ =>
      apply (lh_optr_eq p n) in H; [| exact Hc | rep_lia | rep_lia | rep_lia] end;
    lh_post_open; unf; cbv beta iota; cbn [RA_normal];
    forward; entailer!; try (f_equal; f_equal; lia)
  | let Hp := fresh "Hp" in
    match goal with H: optr i p <> optr j p |- _ =>
      pose proof (lh_ne_isptr p n Hc (lh_optr_ne_ptr p i j H)) as Hp end;
    lh_post_open; unf; cbv beta iota; cbn [RA_normal];
    repeat forward; entailer!; try apply prop_right;
    try (split; apply lh_isptr_optr; assumption);
    try (unfold is_true; rewrite lh_sameblock_optr by assumption; exact I);
    try (rewrite lh_sub_pp_optr by (auto; rep_lia); reflexivity)
  | ].
