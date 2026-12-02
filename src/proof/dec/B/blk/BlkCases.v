(* A function's specification proved by cases on its precondition.  The decoder's block functions take their output
   as a buffer that may be NULL when it is empty (Spec_api6.mbuf): C3 passes an empty dst given as NULL down to them.
   Their bodies are proved twice, on an output array (the existing proofs, against the array form of the
   specification) and on NULL (the short path the C takes then); semax_body_cases joins the two, and
   semax_body_by_cases does it from the array form of the specification through funspec_sub. *)
Require Import VST.floyd.proofauto.
Local Open Scope logic.

Lemma semax_body_cases {cs: compspecs} (V: varspecs) (G: funspecs) (f: function) (i: ident)
    (sig: compcert_rmaps.typesig) (cc: calling_convention) (A: Type) (P Pa Pb: A -> argsEnviron -> mpred)
    (Q: A -> environ -> mpred) (C: A -> Prop) :
  semax_body V G f (i, NDmk_funspec sig cc A Pa Q) ->
  semax_body V G f (i, NDmk_funspec sig cc A Pb Q) ->
  (forall x ga, ~ C x -> P x ga |-- Pa x ga) ->
  (forall x ga, C x -> P x ga |-- Pb x ga) ->
  semax_body V G f (i, NDmk_funspec sig cc A P Q).
Proof.
  intros [Ha1 [Ha2 Ha]] [_ [_ Hb]] HPa HPb. split3; [exact Ha1 | exact Ha2 |].
  intros Espec ts x. specialize (Ha Espec ts x). specialize (Hb Espec ts x). simpl in Ha, Hb |- *.
  destruct (Classical_Prop.classic (C x)) as [Hc | Hc].
  - eapply semax_pre_simple; [| exact Hb].
    intros rho. simpl. unfold close_precondition. apply andp_left2. apply sepcon_derives; [| apply derives_refl].
    Intros vals. Exists vals. apply andp_right; [apply prop_right; split; auto | apply HPb; exact Hc].
  - eapply semax_pre_simple; [| exact Ha].
    intros rho. simpl. unfold close_precondition. apply andp_left2. apply sepcon_derives; [| apply derives_refl].
    Intros vals. Exists vals. apply andp_right; [apply prop_right; split; auto | apply HPa; exact Hc].
Qed.

Lemma semax_body_by_cases {cs: compspecs} (V: varspecs) (G: funspecs) (f: function) (i: ident)
    (sig: compcert_rmaps.typesig) (cc: calling_convention) (A: Type) (P Pa Pb: A -> argsEnviron -> mpred)
    (Q: A -> environ -> mpred) (C: A -> Prop) (phi: funspec) :
  semax_body V G f (i, phi) ->
  funspec_sub phi (NDmk_funspec sig cc A Pa Q) ->
  list_norepet (map fst (fn_params f) ++ map fst (fn_temps f)) ->
  semax_body V G f (i, NDmk_funspec sig cc A Pb Q) ->
  (forall x ga, ~ C x -> P x ga |-- Pa x ga) ->
  (forall x ga, C x -> P x ga |-- Pb x ga) ->
  semax_body V G f (i, NDmk_funspec sig cc A P Q).
Proof.
  intros Hphi Hsub Hlnr Hb HPa HPb. apply semax_body_cases with Pa Pb C; auto.
  exact (semax_body_funspec_sub Hphi Hsub Hlnr).
Qed.
