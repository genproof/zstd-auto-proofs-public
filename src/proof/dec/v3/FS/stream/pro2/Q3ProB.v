(* FS3 streaming, the prologue of ZSTD_decompressStream: statements 2-4 (iend, ip, dst). *)
Require Import Zstd.proof.dec.v3.FS.stream.S3Main.
Require Import Zstd.proof.dec.v3.FS.stream.pro2.Q3ProPure Zstd.proof.dec.v3.FS.stream.pro2.Q3ProC.
Local Open Scope logic.

Section CM_Q3ProB_1.
Context {CMI: Zstd.proof.zstd.CMem.cmem_preds}.


Lemma pro_segB : forall (Espec: OracleKind) DENT TABS BR (a: dsa) REST k,
  pro_hyp Espec DENT TABS BR a REST k ->
  semax (ds_Delta DENT TABS BR) (PROPx [] (LOCALx (pro_L2 a) (SEPx (pro_S0 DENT TABS a k))))
    (sdrop 2 (ds_prologue REST)) (ds_R_x DENT TABS BR a).
Proof.
intros Espec DENT TABS BR a REST k H. pose proof H as H0. destruct H as (HD & HT & Hok & Hbr & PV & HR & HX).
unfold dsa_ok in Hok.
destruct Hok as (Hbo & Hbi & Hsob & Wsho & Wshi & Wshob & Rshb & Hdict & Herr & Hopos & Hosz & Hoc & Hipos & Hisz & Hibs & Hbibs & HI2 & HF6 & Hpos & _).
clear PV HR HX.
pose proof (pro_segC Espec DENT TABS BR a REST k H0) as HE.
unfold pro_L2, pro_L5, pro_S0 in HE |- *. unfold ds_R_x, ds_post_x in HE |- *.
unfold ds_prologue. simpl sdrop.
unfold ds_Delta. simplify_func_tycontext.
(* the input's base: a pointer, or NULL for an empty input (then size = 0 and iend is the base) *)
assert_PROP (is_pointer_or_null (a_ib a) /\ (a_ib a = nullval -> a_isz a = 0)) as Hibp by entailer!.
forward.
forward_if (temp _t'2 (optr (a_isz a) (a_ib a))).
{ assert (Ei: a_ib a <> nullval) by (intros E; destruct Hibp as [_ Hz]; specialize (Hz E); apply H;
    rewrite Hz; reflexivity).
  assert (Hib: isptr (a_ib a)) by (apply pon_ptr; tauto).
  forward. forward. entailer!. apply optr_ptr; auto. }
{ z0. forward. entailer!. match goal with E: ?x = 0 |- context [optr ?x _] => rewrite E end.
  rewrite optr_0 by tauto. reflexivity. }
forward. forward.
(* dst = output->dst: the caller's pointer, the base a_ob a *)
forward. forward.
eapply semax_pre; [| exact HE].
entailer!.
Qed.

End CM_Q3ProB_1.
