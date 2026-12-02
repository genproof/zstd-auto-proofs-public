(* Empty buffers passed as NULL.  The API specifications state a caller's byte buffer that may be NULL when it is
   empty as Spec_api6.mbuf (no bytes at NULL, an array otherwise).  C3 computes with the caller's pointers themselves
   (NULL - NULL by GP_DIFF), so the base of a buffer (nbase) is the buffer, and an empty buffer at NULL needs no
   pointer witness: NULL is weakly valid.  This file holds the facts about mbuf and nbase. *)
Require Import Zstd.proof.zstd.Spec_api6.
Local Open Scope logic.

(* ---------- mbuf ---------- *)

Lemma mbuf_isptr : forall sh n c p, isptr p -> mbuf sh n c p = data_at sh (tarray tuchar n) c p.
Proof. intros sh n c p Hp. unfold mbuf. rewrite if_false; auto. intros ->. exact Hp. Qed.

Lemma mbuf_null : forall sh n c, mbuf sh n c nullval = !! (n = 0 /\ c = []) && emp.
Proof. intros. unfold mbuf. rewrite if_true; auto. Qed.

(* the callers that pass a pointer: data_at is mbuf *)
Lemma data_at_mbuf : forall sh n c p, data_at sh (tarray tuchar n) c p |-- mbuf sh n c p.
Proof.
  intros sh n c p. assert_PROP (isptr p) as Hp by entailer!. rewrite mbuf_isptr by auto. apply derives_refl.
Qed.

Lemma data_at__mbuf : forall sh n p, data_at_ sh (tarray tuchar n) p |-- mbuf sh n (Zrepeat Vundef n) p.
Proof.
  intros sh n p. eapply derives_trans; [| apply data_at_mbuf]. unfold data_at_. apply derives_refl.
Qed.

Lemma mbuf_local_facts : forall sh n c p,
  0 <= n -> mbuf sh n c p |-- !! (Zlength c = n /\ (p = nullval -> n = 0 /\ c = [])).
Proof.
  intros sh n c p Hn. unfold mbuf. destruct (eq_dec p nullval) as [E | E].
  - Intros. subst. apply prop_right. split; [reflexivity | auto].
  - entailer!.
Qed.

(* ---------- the base of a buffer that may be NULL ---------- *)

(* On the previous code a NULL buffer got ZSTD_emptyBuffer as its base (the old fix F9).  C3 keeps the NULL
   pointer and computes NULL - NULL with GP_DIFF, so the base of a buffer is the buffer itself. *)
Definition nbase (gv: globals) (p: val) : val := p.
Arguments nbase : simpl never.

Lemma nbase_ptr : forall gv p, p <> nullval -> nbase gv p = p.
Proof. intros. reflexivity. Qed.

Lemma nbase_null : forall gv, nbase gv nullval = nullval.
Proof. intros. reflexivity. Qed.

Lemma nbase_cases : forall gv p, (p <> nullval /\ nbase gv p = p) \/ (p = nullval /\ nbase gv p = nullval).
Proof. intros. unfold nbase. destruct (eq_dec p nullval); auto. Qed.

(* ---------- witnesses ---------- *)

Lemma pws_pred_cons : forall w W, pws_pred (w :: W) = pw_pred w * pws_pred W.
Proof. intros. reflexivity. Qed.

(* buf_ok is kept when a witness is added *)
Lemma buf_ok_cons : forall w W sh n p, buf_ok W sh n p -> buf_ok (w :: W) sh n p.
Proof.
  intros w W sh n p Hb. unfold buf_ok in *. rewrite pws_pred_cons.
  rewrite sepcon_assoc. eapply derives_trans; [apply sepcon_derives; [apply derives_refl | exact Hb] |].
  apply andp_right; [apply sepcon_weak_valid_pointer2 | apply sepcon_weak_valid_pointer2];
  [apply andp_left1 | apply andp_left2]; apply derives_refl.
Qed.

(* ---------- the array at the base ---------- *)

(* an array at the base of a buffer is the buffer as mbuf (an array at NULL is impossible) *)
Lemma base_mbuf : forall gv sh n c p,
  (p = nullval -> n = 0) -> data_at sh (tarray tuchar n) c (nbase gv p) |-- mbuf sh n c p.
Proof.
  (* the base is the buffer itself; an array at NULL is impossible (data_at implies isptr) *)
  intros gv sh n c p H. unfold mbuf, nbase. destruct (eq_dec p nullval) as [E | E].
  - subst p. assert_PROP (field_compatible (tarray tuchar n) [] nullval) as Hp by entailer!. destruct Hp; contradiction.
  - apply derives_refl.
Qed.
