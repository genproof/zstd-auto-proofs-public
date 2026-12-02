(* GP_DIFF(a, b) of the block decoder (Patch 1: `(a) == (b) ? 0 : (a) - (b)`, no NULL - NULL): clightgen turns it
   into `if (a == b) t = 0; else t = a - b;`.  For two pointers into one object (offsets x and y of the base q) both
   branches leave t = x - y.  These are the facts the sequence decoders' last-literals test and result need. *)
Require Import VST.floyd.proofauto.
Local Open Scope logic.

(* the equality test of two pointers into one object needs both weakly valid *)
Lemma gd_test_eq {cs: compspecs} (q: val) (x y: Z) (R: mpred) : isptr q ->
  (R |-- weak_valid_pointer (offset_val x q)) -> (R |-- weak_valid_pointer (offset_val y q)) ->
  R |-- denote_tc_test_eq (offset_val x q) (offset_val y q).
Proof.
  intros Hq Hx Hy. destruct q; try contradiction. simpl offset_val in *.
  Transparent denote_tc_test_eq. unfold denote_tc_test_eq. simpl. unfold test_eq_ptrs, sameblock.
  destruct (peq b b); [| congruence]. simpl. apply andp_right; assumption.
Qed.
Opaque denote_tc_test_eq.

(* the then-branch: two equal pointers into one object are at the same offset *)
Lemma gd_off_inj (q: val) (x y: Z) : isptr q ->
  0 <= x <= Ptrofs.max_unsigned -> 0 <= y <= Ptrofs.max_unsigned ->
  offset_val x q = offset_val y q -> x = y.
Proof.
  intros Hq Hx Hy E. destruct q; try contradiction. cbn [offset_val] in E.
  assert (E2: Ptrofs.add i (Ptrofs.repr x) = Ptrofs.add i (Ptrofs.repr y)) by congruence. clear E.
  apply (f_equal (fun z => Ptrofs.sub z i)) in E2.
  rewrite !Ptrofs.sub_add_l, !Ptrofs.sub_idem, !Ptrofs.add_zero_l in E2.
  apply (f_equal Ptrofs.unsigned) in E2. rewrite !Ptrofs.unsigned_repr in E2 by lia. exact E2.
Qed.

(* the else-branch: one block, the difference of the offsets *)
Lemma gd_sameblock (q: val) (x y: Z) : isptr q -> is_true (sameblock (offset_val x q) (offset_val y q)).
Proof.
  intros Hq. destruct q; try contradiction. simpl. unfold sameblock. destruct (peq b b); [reflexivity | congruence].
Qed.

Lemma gd_sub_pp {cs: compspecs} (q: val) (x y: Z) : isptr q ->
  force_val (sem_sub_pp tuchar (offset_val x q) (offset_val y q)) = Vlong (Int64.repr (x - y)).
Proof.
  intros Hq. destruct q; try contradiction. unfold sem_sub_pp. simpl. rewrite if_true by auto. simpl.
  rewrite (Ptrofs.add_commut i (Ptrofs.repr x)), (Ptrofs.add_commut i (Ptrofs.repr y)).
  rewrite Ptrofs.sub_shifted. change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by reflexivity.
  unfold Vptrofs. simpl. f_equal. unfold Ptrofs.to_int64. apply Int64.eqm_samerepr.
  unfold Ptrofs.sub. rewrite !Ptrofs.unsigned_repr_eq. rewrite <- Zminus_mod.
  change Ptrofs.modulus with Int64.modulus. apply Int64.eqm_sym. apply Zbits.eqmod_mod. reflexivity.
Qed.

Lemma gd_sub {cs: compspecs} (q: val) (x y: Z) : isptr q ->
  force_val (sem_binary_operation' Osub (tptr tuchar) (tptr tuchar) (offset_val x q) (offset_val y q)) =
  Vlong (Int64.repr (x - y)).
Proof. intros. apply gd_sub_pp; auto. Qed.

(* the NULL case (an empty output passed as NULL): NULL == NULL, t = 0 *)
Lemma gd_test_eq_null {cs: compspecs} : emp |-- denote_tc_test_eq nullval nullval.
Proof.
  Transparent denote_tc_test_eq. unfold denote_tc_test_eq. simpl. entailer!. Opaque denote_tc_test_eq.
Qed.
