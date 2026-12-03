(** [minted_spec t] says that the right run has created every nonce in [t].
    It plays the role of [minted] for the right run. *)

From elpi.apps Require Import locker.
From reloc Require Import reloc.
From cryptis Require Import lib.
From cryptis.lib Require Import sms poly frac.
From cryptis.core Require Import term.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section MintedSpec.

Context `{!relocG Σ}.

Abbreviation iProp := (iProp Σ).

Definition minted_spec_loc (a : loc) : iProp :=
  a ↦ₛ□ #().

#[global] Instance Persistent_minted_spec_loc a :
  Persistent (minted_spec_loc a).
Proof. apply _. Qed.

#[global] Instance Timeless_minted_spec_loc a :
  Timeless (minted_spec_loc a).
Proof. apply _. Qed.

lock Definition minted_spec t : iProp :=
  [∗ set] a ∈ nonces_of_term t, minted_spec_loc (nonce_loc a).

#[global] Instance Persistent_minted_spec t : Persistent (minted_spec t).
Proof. rewrite unlock; apply _. Qed.

#[global] Instance Timeless_minted_spec t : Timeless (minted_spec t).
Proof. rewrite unlock; apply _. Qed.

Lemma subterm_minted_spec t1 t2 :
  subterm t1 t2 → minted_spec t2 -∗ minted_spec t1.
Proof.
rewrite unlock !big_sepS_forall; iIntros "%sub m_t2 %t %t_t1".
move/subterm_nonces_of_term in sub.
iApply "m_t2". iPureIntro. set_solver.
Qed.

Lemma minted_spec_TInt n : minted_spec (TInt n) ⊣⊢ True.
Proof. by rewrite unlock nonces_of_termE /= big_sepS_empty. Qed.

Lemma minted_spec_TPair t1 t2 : minted_spec (TPair t1 t2) ⊣⊢ minted_spec t1 ∧ minted_spec t2.
Proof.
by rewrite unlock nonces_of_termE /= !big_sepS_union_pers.
Qed.

Lemma minted_spec_TNonce a : minted_spec (TNonce a) ⊣⊢ minted_spec_loc (nonce_loc a).
Proof.
by rewrite unlock nonces_of_termE /= big_sepS_singleton.
Qed.

Lemma minted_spec_TKey kt t : minted_spec (TKey kt t) ⊣⊢ minted_spec t.
Proof. by rewrite unlock nonces_of_termE /=. Qed.

Lemma minted_spec_TSeal k t : minted_spec (TSeal k t) ⊣⊢ minted_spec k ∧ minted_spec t.
Proof.
by rewrite unlock nonces_of_termE /= !big_sepS_union_pers.
Qed.

Lemma minted_spec_THash t : minted_spec (THash t) ⊣⊢ minted_spec t.
Proof. by rewrite unlock nonces_of_termE /=. Qed.

Lemma minted_spec_TInv t : minted_spec (TInv t) ⊣⊢ minted_spec t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma minted_spec_TGInv t : minted_spec (TGInv t) ⊣⊢ minted_spec t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma minted_spec_TOpp t : minted_spec (TOpp t) ⊣⊢ minted_spec t.
Proof. by rewrite unlock nonces_of_termE. Qed.

Lemma all_minted_spec_TMul t1 t2 :
  minted_spec t1 ∧ minted_spec t2 ⊢ minted_spec (TMul t1 t2).
Proof.
rewrite unlock !big_sepS_forall; iIntros "[H1 H2]" (l) "%l_in".
move: l_in => /nonces_of_term_TMul_subseteq /elem_of_union [?|?].
- by iApply "H1".
- by iApply "H2".
Qed.

Lemma all_minted_spec_TSum t1 t2 :
  minted_spec t1 ∧ minted_spec t2 ⊢ minted_spec (TSum t1 t2).
Proof.
rewrite unlock !big_sepS_forall; iIntros "[H1 H2]" (l) "%l_in".
move: l_in => /nonces_of_term_TSum_subseteq /elem_of_union [?|?].
- by iApply "H1".
- by iApply "H2".
Qed.

Lemma minted_spec_TGOne : ⊢ minted_spec TGOne.
Proof. by rewrite unlock nonces_of_term_TGOne big_sepS_empty. Qed.

Lemma all_minted_spec_TGMul t1 t2 :
  minted_spec t1 ∧ minted_spec t2 ⊢ minted_spec (TGMul t1 t2).
Proof.
rewrite unlock !big_sepS_forall; iIntros "[H1 H2]" (l) "%l_in".
move: l_in => /nonces_of_term_TGMul_subseteq /elem_of_union [?|?].
- by iApply "H1".
- by iApply "H2".
Qed.

Lemma minted_spec_atoms t :
  minted_spec t ⊣⊢ [∗ list] t' ∈ atoms t, minted_spec t'.
Proof.
rewrite unlock (nonces_of_term_atoms t).
by rewrite big_sepS_union_list_pers big_sepL_fmap.
Qed.

Lemma minted_spec_TExp t1 t2 :
  negb (is_dh t1) → to_frac t2 ≠ Frac.zero →
  minted_spec (TExp t1 t2) ⊣⊢ minted_spec t1 ∧ minted_spec t2.
Proof.
move=> nd ne.
by rewrite unlock (nonces_of_term_TExp nd ne) big_sepS_union_pers.
Qed.

Lemma all_minted_spec_TExp t1 t2 :
  minted_spec t1 ∧ minted_spec t2 ⊢ minted_spec (TExp t1 t2).
Proof.
rewrite unlock !big_sepS_forall.
iIntros "[H1 H2]" (l) "%l_in".
move: l_in => /nonces_of_term_TExp_subseteq /elem_of_union [?|?].
- by iApply "H1".
- by iApply "H2".
Qed.

Lemma all_minted_spec_TExp_mono k (ν : MSet.mset term) :
  (∀ x, x ∈ ν → negb (is_mod x)) →
  minted_spec k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted_spec x) -∗
  minted_spec (TExp k (TFrac (Poly.mono ν))).
Proof.
move=> νA; iIntros "#mk #mν"; iApply all_minted_spec_TExp; iSplit => //.
iEval (rewrite minted_spec_atoms); iApply big_sepL_forall.
iIntros (? x xa%list_elem_of_lookup_2); iApply "mν"; iPureIntro.
move: xa; rewrite elem_of_atoms_frac (to_frac_mono νA).
rewrite /Frac.vars Frac.num_of_poly Frac.den_of_poly elem_of_app.
case=> /Poly.elem_of_vars [m [mr xm]]; last first.
  move: mr xm; rewrite Poly.oneE Poly.elem_of_monos_mono => ->.
  by move=> xm; case: (MSet.not_elem_of_empty _ xm).
by move: mr xm; rewrite Poly.elem_of_monos_mono => ->.
Qed.

Lemma minted_spec_dh t k :
  to_frac (log k t) ≠ Frac.zero →
  minted_spec t ⊢ minted_spec k ∧
    □ ∀ y, ⌜y ∈ Frac.vars (to_frac (log k t))⌝ → minted_spec y.
Proof.
move=> nk; iIntros "#m"; iSplit.
  by iApply (subterm_minted_spec with "m"); exact: subterm_log_base.
iIntros "!> %y %yv"; iApply (subterm_minted_spec with "m").
by apply: subterm_log; apply/elem_of_atoms_frac.
Qed.

Lemma minted_spec_bases t :
  minted_spec t ⊢ [∗ set] k ∈ bases t, minted_spec k.
Proof.
iIntros "#m"; iApply big_sepS_intro; iIntros "!> %k %kt".
by iDestruct (minted_spec_dh (proj1 (elem_of_bases k t) kt) with "m") as "[$ _]".
Qed.

Lemma minted_spec_nonces_of_term t :
  minted_spec t ⊣⊢ [∗ set] a ∈ nonces_of_term t, minted_spec (TNonce a).
Proof.
rewrite {1}unlock. apply: big_sepS_proper => a a_t.
by rewrite minted_spec_TNonce.
Qed.

Lemma minted_spec_to_list t ts :
  Spec.to_list t = Some ts →
  minted_spec t -∗ [∗ list] t' ∈ ts, minted_spec t'.
Proof.
elim/term_ind': t ts => //=.
  by case=> // [] ts [<-] /=; iIntros "?".
move=> t _ tl IH ts.
case e: (Spec.to_list tl) => [ts'|] // [<-] /=.
rewrite minted_spec_TPair /=; iIntros "[??]"; iFrame.
by iApply IH.
Qed.

Lemma minted_spec_of_list ts :
  minted_spec (Spec.of_list ts) ⊣⊢
  [∗ list] t ∈ ts, minted_spec t.
Proof.
rewrite [Spec.of_list]unlock.
elim: ts => [|t ts IH]; first by rewrite minted_spec_TInt.
by rewrite minted_spec_TPair /= IH bi.persistent_and_sep.
Qed.

Lemma minted_spec_Tag N : ⊢ minted_spec (Tag N).
Proof. by rewrite [Tag]unlock minted_spec_TInt. Qed.

Lemma minted_spec_tag N t : minted_spec (Spec.tag (Tag N) t) ⊣⊢ minted_spec t.
Proof.
rewrite [Spec.tag]unlock minted_spec_TPair; iSplit.
- by iIntros "[_ ?]".
- iIntros "?"; iSplit => //. iApply minted_spec_Tag.
Qed.

Lemma minted_spec_pkey k : minted_spec (Spec.pkey k) ⊣⊢ minted_spec k.
Proof.
by case: k => // - [] //= ?; rewrite !minted_spec_TKey.
Qed.

Lemma minted_spec_aenc k : minted_spec (AEncKey k) ⊣⊢ minted_spec k.
Proof. by rewrite [term_of_aenc_key]unlock minted_spec_TKey. Qed.

Lemma minted_spec_senc k : minted_spec (SEncKey k) ⊣⊢ minted_spec k.
Proof. by rewrite [term_of_senc_key]unlock minted_spec_TKey. Qed.

Lemma minted_spec_sign k : minted_spec (SignKey k) ⊣⊢ minted_spec k.
Proof. by rewrite [term_of_sign_key]unlock minted_spec_TKey. Qed.

Definition mintable_spec t : iProp := ¬ minted_spec t ∧ |==> minted_spec t.

Lemma mintable_spec_alloc a : (nonce_loc a) ↦ₛ #() -∗ mintable_spec a.
Proof.
rewrite /mintable_spec minted_spec_TNonce. iIntros "Ha"; iSplit.
- iIntros "contra". iCombine "Ha contra" gives %[contra _].
  by move/dfrac_valid_own_l: contra; auto.
- by iMod (pointstoS_persist with "Ha").
Qed.

Lemma mintable_spec_alloc_2 a t :
□ (minted_spec a ↔ minted_spec t) -∗
  mintable_spec a -∗ mintable_spec t.
Proof.
iIntros "#[H1 H2] H".
rewrite /mintable_spec.
iSplit.
- iDestruct "H" as "[H _]".
  iIntros "contra".
  iApply "H".
  by iApply "H2".
- iDestruct "H" as "[_ H]".
  iMod "H" as "H".
  iModIntro.
  by iApply "H1".
Qed.

End MintedSpec.
