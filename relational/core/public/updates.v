(** * Ghost state updates for [public_inv]

The right hand side lemmas are identical, but use primed names and refer to
[term_meta_spec] instead of [term_meta] wherever applicable.

** Section [StatesUpdates]

- [public_states_l_extend] adds [t ↦ Pending t'] in [states_l].  It takes
  [hidden_by_chain_l t], which keeps [t] hidden.
- [linked_extend] combines [public_states_l_extend] and
  [public_states_r_extend].  [linked_extend_states_meta_via] does the same for
  two terms hidden by known chains, and gives back their records.
- [public_lock_Secret_l] turns [t ↦ Pending t'] into [t ↦ Secret].
- [public_secret_l] directly produces [t ↦ Secret].  It takes
  [hidden_by_chain_l t], like [public_states_l_extend].
- The [public_lock_PublicLink] family and [public_extend] produce
  [publicly_linked]. They accept various combinations of not being in
  [states_l] already and being marked [Pending] in it. See the comment on
  [public_lock_PublicLink] for more details.  They take
  [publicly_linked_deposit_l] and [publicly_linked_deposit_r], and the
  tokens showing that nothing holds [t] or [t'] back.  A [Pending] term gets
  its [hidden_by_chain_l] back.
- [public_lock_PublicLink_base] makes public a term hidden by a known
  chain together with the nonce at the base of the chain, and gives back
  what the term held back on the rest of the chain.

** Section [SealRelease]

- [public_TSeal_release_AEnc_holds_back_key_l_fupd] and its symmetric counterparts
  release a public ciphertext's hold on its encryption key once its payload
  is public. *)

From iris.algebra Require Import gmap gset.
From reloc Require Import reloc.
From cryptis Require Import cryptis.
From cryptis.hyper.core Require Import term_meta_spec.
From cryptis.hyper.core.public Require Import state states base.
Import State.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section PublicUpdates.

Context `{!relocG Σ, !publicGS Σ}.

Abbreviation iProp := (iProp Σ).
Abbreviation iPropO := (iPropO Σ).

Implicit Types t : term.
Implicit Types st : state.
Implicit Types states_l states_r : gmap term state.
Implicit Types P : term -> term -> iProp.

Section StatesUpdates.

#[local] Lemma public_states_l_extend_with E t t' (R : iProp) :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  (states_token_l t ==∗ states_meta_l t ∗ not_publicly_linked_deposit_l t ∗ R) -∗
  states_token_l t -∗
  |={E}=> linked_in_l t t' ∗ pending_in_l t t' ∗ R.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hhidden Htt".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & Hstates_r & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_fresh states_l t with "Hmeta_states_l Htt") as "%Hfresh".
iMod (own_update with "Hstates_l") as "[Hstates_l Hstates_frag_t]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t (● Some (Pending t') ⋅ ◯ Some (Pending t')));
    last by apply auth_both_valid.
  rewrite lookup_fmap Hfresh //. }
iDestruct "Hstates_frag_t" as "[[Hstates_t_frag Hstates_t_frag'] Hstates_frag_t]".
iMod ("Hhidden" with "Htt") as "(#Hmeta_states_t & Hhidden & HR)".
iModIntro. iSplitR "Hstates_frag_t Hstates_t_frag' HR"; last by iFrame "∗#".
iAssert (states_l_deposits (<[t := Pending t']> states_l))
  with "[Hhidden Hdeposits_l]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert //. iFrame. }
iModIntro. iExists (<[t := Pending t']> states_l), states_r.
iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag Hstates_t_frag".
{ iSplitL.
  - rewrite /states_auth_l fmap_insert big_sepM_insert //. iFrame.
  - rewrite dom_insert_L big_sepS_insert; last by apply not_elem_of_dom.
    iFrame "#". }
iIntros (??) "%Hstates".
rewrite lookup_insert in Hstates; case_decide; first naive_solver.
by iApply "HPublicLink_consistent".
Qed.

#[local] Lemma public_states_r_extend_with E t t' (R : iProp) :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  (states_token_r t' ==∗ states_meta_r t' ∗ not_publicly_linked_deposit_r t' ∗ R) -∗
  states_token_r t' -∗
  |={E}=> linked_in_r t t' ∗ pending_in_r t t' ∗ R.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hhidden Htts".
iInv "Hinv" as ">(%states_l & %states_r &
                  (Hstates_l & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_r_fresh states_r t' with "Hmeta_states_r Htts") as "%Hfresh".
iMod (own_update with "Hstates_r") as "[Hstates_r Hstates_frag_t']".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t' (● Some (Pending t) ⋅ ◯ Some (Pending t)));
    last by apply auth_both_valid.
  rewrite lookup_fmap Hfresh //. }
iDestruct "Hstates_frag_t'" as "[[Hstates_t'_frag Hstates_t'_frag'] Hstates_frag_t']".
iMod ("Hhidden" with "Htts") as "(#Hmeta_states_t' & Hhidden & HR)".
iModIntro. iSplitR "Hstates_frag_t' Hstates_t'_frag' HR"; last by iFrame "∗#".
iAssert (states_r_deposits (<[t' := Pending t]> states_r))
  with "[Hhidden Hdeposits_r]" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert //. iFrame. }
iModIntro. iExists states_l, (<[t' := Pending t]> states_r).
iFrame. iFrame "#".
iSplitL "Hstates_r Hstates_r_frag Hstates_t'_frag".
{ iSplitL.
  - rewrite /states_auth_r fmap_insert big_sepM_insert //. iFrame.
  - rewrite dom_insert_L big_sepS_insert; last by apply not_elem_of_dom.
    iFrame "#". }
iIntros (??) "%Hstates".
rewrite lookup_insert in Hstates; case_decide; first naive_solver.
by iApply "HPublicLink_consistent_r".
Qed.

Lemma public_states_l_extend E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  hidden_by_chain_l t -∗
  states_token_l t -∗
  |={E}=> linked_in_l t t' ∗ pending_in_l t t'.
Proof.
iIntros (HE) "#Hctx Hhidden Htt".
iMod (public_states_l_extend_with t t' True%I HE with "Hctx [Hhidden] Htt") as "($ & $ & _)";
  last done.
iIntros "Htt". iDestruct "Hhidden" as "[%Hn|(%path & %tbase & Hhidden)]".
- iMod (states_meta_l_set with "Htt") as "[$ _]". iModIntro. by iSplit; first iLeft.
- iMod (states_meta_l_set with "Htt") as "[$ Hvia_tok]".
  iMod (states_meta_via_l_set _ path tbase with "Hvia_tok") as "#via".
  iModIntro.
  iSplit; last done. iRight. iExists path, tbase. by iFrame.
Qed.

Lemma public_states_r_extend E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  hidden_by_chain_r t' -∗
  states_token_r t' -∗
  |={E}=> linked_in_r t t' ∗ pending_in_r t t'.
Proof.
iIntros (HE) "#Hctx Hhidden Htts".
iMod (public_states_r_extend_with t t' True%I HE with "Hctx [Hhidden] Htts") as "($ & $ & _)";
  last done.
iIntros "Htts". iDestruct "Hhidden" as "[%Hn|(%path & %t'base & Hhidden)]".
- iMod (states_meta_r_set with "Htts") as "[$ _]". iModIntro. by iSplit; first iLeft.
- iMod (states_meta_r_set with "Htts") as "[$ Hvia_tok]".
  iMod (states_meta_via_r_set _ path t'base with "Hvia_tok") as "#via".
  iModIntro.
  iSplit; last done. iRight. iExists path, t'base. by iFrame.
Qed.

Lemma linked_extend_states_meta_via E t t' path tbase path' t'base :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  holds_back_chain_l t path tbase -∗
  holds_back_chain_r t' path' t'base -∗
  states_token_l t -∗
  states_token_r t' -∗
  |={E}=> linked t t' ∗ pending_in_l t t' ∗ pending_in_r t t' ∗
          states_meta_via_l t path tbase ∗ states_meta_via_r t' path' t'base.
Proof.
iIntros (HE) "#Hctx Hhidden Hhidden' Htt Htts".
iMod (public_states_l_extend_with t t' (states_meta_via_l t path tbase) HE
        with "Hctx [Hhidden] Htt") as "(#? & $ & #$)".
{ iIntros "Htt". iMod (states_meta_l_set with "Htt") as "[$ Hvia_tok]".
  iMod (states_meta_via_l_set _ path tbase with "Hvia_tok") as "#via".
  iModIntro.
  iSplitL; last done. iRight. iExists path, tbase. by iFrame. }
iMod (public_states_r_extend_with t t' (states_meta_via_r t' path' t'base) HE
        with "Hctx [Hhidden'] Htts") as "(#? & $ & #$)".
{ iIntros "Htts". iMod (states_meta_r_set with "Htts") as "[$ Hvia_tok]".
  iMod (states_meta_via_r_set _ path' t'base with "Hvia_tok") as "#via".
  iModIntro.
  iSplitL; last done. iRight. iExists path', t'base. by iFrame. }
iModIntro. rewrite /linked. by iFrame "#".
Qed.

Lemma linked_extend E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  hidden_by_chain_l t -∗
  hidden_by_chain_r t' -∗
  states_token_l t -∗
  states_token_r t' -∗
  |={E}=> linked t t' ∗ pending_in_l t t' ∗ pending_in_r t t'.
Proof.
iIntros (HE) "#Hctx Hhidden Hhidden' Htt Htts".
iMod (public_states_l_extend t t' with "Hctx Hhidden Htt") as "[#? ?]" => //.
iMod (public_states_r_extend t t' with "Hctx Hhidden' Htts") as "[#? ?]" => //.
iModIntro. rewrite /linked. iFrame "#∗".
Qed.

Lemma public_lock_Secret_l E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  pending_in_l t t' -∗
  |={E}=> secret_in_l t.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hl_frac".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & Hstates_r & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_pending_in_l_lookup with "Hstates_l Hl_frac") as "%Hpltt'".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hstates_l_frag") as "[Hl_frac2 Hstates_l_frag]".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hdeposits_l") as "[Hdep_t Hdeposits_l]".
iCombine "Hl_frac Hl_frac2" as "Hl".
iMod (own_update_2 with "Hstates_l Hl") as "[Hstates_l Hl]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some Secret ⋅ ◯ Some Secret)
    (● Some Secret ⋅ ◯ Some Secret)); first by rewrite lookup_fmap Hpltt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_Secret. }
iDestruct "Hl" as "[_ #Hl]".
iModIntro. iSplitL; last by iFrame "#".
iAssert (states_l_deposits (<[t := Secret]> states_l))
  with "[Hdep_t Hdeposits_l]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert_delete. iFrame. }
iModIntro. iExists (<[t := Secret]> states_l), states_r.
rewrite /public_inv. iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag".
{ rewrite /states_auth_l fmap_insert big_sepM_insert_delete dom_insert_lookup_L //.
  iFrame. iFrame "#". }
iIntros (??) "%Hstates".
rewrite lookup_insert in Hstates; case_decide; first naive_solver.
by iApply "HPublicLink_consistent".
Qed.

Lemma public_lock_Secret_r E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  pending_in_r t t' -∗
  |={E}=> secret_in_r t'.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hr_frac".
iInv "Hinv" as ">(%states_l & %states_r &
                  (Hstates_l & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_r_pending_in_r_lookup with "Hstates_r Hr_frac") as "%Hprtt'".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hstates_r_frag") as "[Hr_frac2 Hstates_r_frag]".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hdeposits_r") as "[Hdep_t' Hdeposits_r]".
iCombine "Hr_frac Hr_frac2" as "Hr".
iMod (own_update_2 with "Hstates_r Hr") as "[Hstates_r Hr]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some Secret ⋅ ◯ Some Secret)
    (● Some Secret ⋅ ◯ Some Secret)); first by rewrite lookup_fmap Hprtt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_Secret. }
iDestruct "Hr" as "[_ #Hr]".
iModIntro. iSplitL; last by iFrame "#".
iAssert (states_r_deposits (<[t' := Secret]> states_r))
  with "[Hdep_t' Hdeposits_r]" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert_delete. iFrame. }
iModIntro. iExists states_l, (<[t' := Secret]> states_r).
rewrite /public_inv. iFrame. iFrame "#".
iSplitL "Hstates_r Hstates_r_frag".
{ rewrite /states_auth_r fmap_insert big_sepM_insert_delete dom_insert_lookup_L //.
  iFrame. iFrame "#". }
iIntros (??) "%Hstates".
rewrite lookup_insert in Hstates; case_decide; first naive_solver.
by iApply "HPublicLink_consistent_r".
Qed.

Lemma public_secret_l E t :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  hidden_by_chain_l t -∗
  states_token_l t -∗
  |={E}=> secret_in_l t.
Proof.
iIntros (HE) "#Hctx Hhidden Htt".
iMod (public_states_l_extend t t with "Hctx Hhidden Htt") as "[_ Hpend]" => //.
by iMod (public_lock_Secret_l with "Hctx Hpend") as "#?".
Qed.

Lemma public_secret_r E t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  hidden_by_chain_r t' -∗
  states_token_r t' -∗
  |={E}=> secret_in_r t'.
Proof.
iIntros (HE) "#Hctx Hhidden Htts".
iMod (public_states_r_extend t' t' with "Hctx Hhidden Htts") as "[_ Hpend]" => //.
by iMod (public_lock_Secret_r with "Hctx Hpend") as "#?".
Qed.

(** You will probably need a custom version of this lemma tailored to the
declassification you want to attempt.

For example, say you have [(nonce, msg) ↦ Pending (nonce', msg')], where
[PUB⟨msg, msg'⟩], and the deposit of [(nonce, msg)] keeps
[holds_back_l (nonce, msg) nonce] and that of [(nonce', msg')] keeps
[holds_back_r (nonce', msg') nonce'].

When trying to change it to [(nonce, msg) ↦ PublicLink (nonce', msg')], proving
the precondition
[[
publicly_linked (nonce, msg) (nonce', msg') -∗ PUB⟨(nonce, msg), (nonce', msg')⟩
]]
will require that you have [publicly_linked nonce nonce'] in the recursive
case.

But to get that, you will need the whole [not_held_back_l nonce] and
[not_held_back_r nonce'], including the holds of [(nonce, msg)] and
[(nonce', msg')]. Those come back only when [(nonce, msg)] and
[(nonce', msg')] transition to [PublicLink], which will require you to prove
[PUB⟨(nonce, msg), (nonce', msg')⟩]. This is circular.

To get around this, you should open the invariant and do all of the
transitions at once. This depends on the structure of the terms you are trying
to declassify and the chains of parts that keep them hidden, so you need to
come up with your own custom lemma. Feel free to use these lemmas as
templates; [public_lock_PublicLink_base] is one for the case above.

If the declassification is deterministic, you can directly construct
[t ↦ PublicLink t'] from the tokens instead of going through [t ↦ Pending t']
first ([public_extend]).

Since [publicly_linked t t' → linked t t'], you can use it to prove [PUB]. *)
Lemma public_lock_PublicLink E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  (publicly_linked t t' -∗ PUB⟨t, t'⟩) -∗
  publicly_linked_deposit_l t t' -∗
  publicly_linked_deposit_r t t' -∗
  not_held_back_l t -∗
  not_held_back_r t' -∗
  pending_in_l t t' -∗
  pending_in_r t t' -∗
  |={E}=> publicly_linked t t' ∗ hidden_by_chain_l t ∗ hidden_by_chain_r t'.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hlink_pub Hsl Hsr Hheld_l Hheld_r Hl_frac Hr_frac".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_pending_in_l_lookup with "Hstates_l Hl_frac") as "%Hpltt'".
iPoseProof (states_r_pending_in_r_lookup with "Hstates_r Hr_frac") as "%Hprtt'".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hstates_l_frag") as "[Hl_frac2 Hstates_l_frag]".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hstates_r_frag") as "[Hr_frac2 Hstates_r_frag]".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hdeposits_l") as "[Hdep_t Hdeposits_l]".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hdeposits_r") as "[Hdep_t' Hdeposits_r]".
iCombine "Hl_frac Hl_frac2" as "Hl". iCombine "Hr_frac Hr_frac2" as "Hr".
iMod (own_update_2 with "Hstates_l Hl") as "[Hstates_l Hl]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t'))
    (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t'))); first by rewrite lookup_fmap Hpltt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_PublicLink. }
iMod (own_update_2 with "Hstates_r Hr") as "[Hstates_r Hr]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t))
    (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t))); first by rewrite lookup_fmap Hprtt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_PublicLink. }
iDestruct "Hl" as "[_ #Hl]". iDestruct "Hr" as "[_ #Hr]".
iAssert (states_l_deposits (<[t := PublicLink t']> states_l))
  with "[Hsl Hheld_l Hdeposits_l]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert_delete. iFrame. }
iAssert (states_r_deposits (<[t' := PublicLink t]> states_r))
  with "[Hsr Hheld_r Hdeposits_r]" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert_delete. iFrame. }
iDestruct (not_publicly_linked_deposit_l_hidden_by_chain_l with "Hdep_t") as "Hdep_t".
iDestruct (not_publicly_linked_deposit_r_hidden_by_chain_r with "Hdep_t'") as "Hdep_t'".
iModIntro. iSplitR "Hdep_t Hdep_t'"; last by iFrame "#∗".
iModIntro. iExists (<[t := PublicLink t']> states_l), (<[t' := PublicLink t]> states_r).
rewrite /public_inv /states_auth_l /states_auth_r.
iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag Hstates_r Hstates_r_frag".
{ iSplitL "Hstates_l Hstates_l_frag"; last iSplitL "Hstates_r Hstates_r_frag".
  - rewrite /states_auth_l fmap_insert big_sepM_insert_delete. iFrame.
  - rewrite /states_auth_r fmap_insert big_sepM_insert_delete. iFrame.
  - rewrite !dom_insert_lookup_L //. iFrame "#". }
iDestruct ("Hlink_pub" with "[]") as "#Hpub_tt'"; first by iFrame "#".
iSplitL "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent_r".
Qed.

Lemma public_lock_PublicLink_base E t t' path tbase path' t'base :
  ↑cryptisN ⊆ E →
  ¬ is_nonce t → ¬ is_nonce t' →
  hypercryptis_ctx -∗
  states_meta_via_l t path tbase -∗
  states_meta_via_r t' path' t'base -∗
  (publicly_linked tbase t'base -∗ publicly_linked t t' -∗ PUB⟨t, t'⟩) -∗
  (publicly_linked tbase t'base -∗ PUB⟨tbase, t'base⟩) -∗
  publicly_linked_deposit_l t t' -∗
  publicly_linked_deposit_r t t' -∗
  not_held_back_l t -∗
  not_held_back_r t' -∗
  pending_in_l t t' -∗
  pending_in_r t t' -∗
  publicly_linked_deposit_l tbase t'base -∗
  publicly_linked_deposit_r tbase t'base -∗
  (holds_back_l t tbase -∗ not_held_back_l tbase) -∗
  (holds_back_r t' t'base -∗ not_held_back_r t'base) -∗
  states_token_l tbase -∗
  states_token_r t'base -∗
  |={E}=> publicly_linked t t' ∗ publicly_linked tbase t'base ∗
          ([∗ list] t1 ∈ path, holds_back_l t t1) ∗
          ([∗ list] t1' ∈ path', holds_back_r t' t1').
Proof.
iIntros (HE Ht Ht') "#(_ & _ & Hinv) #Hvia #Hvia' Hpub_t Hpub_base Hsl Hsr Hheld_l Hheld_r
  Hl_frac Hr_frac Hsl_base Hsr_base Hheld_base Hheld_base' Htt Htts".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_pending_in_l_lookup with "Hstates_l Hl_frac") as "%Hpltt'".
iPoseProof (states_r_pending_in_r_lookup with "Hstates_r Hr_frac") as "%Hprtt'".
iPoseProof (states_l_fresh states_l tbase with "Hmeta_states_l Htt") as "%Hfresh_l".
iPoseProof (states_r_fresh states_r t'base with "Hmeta_states_r Htts") as "%Hfresh_r".
have Hne_l : t ≠ tbase by move=> e; rewrite -e Hpltt' in Hfresh_l.
have Hne_r : t' ≠ t'base by move=> e; rewrite -e Hprtt' in Hfresh_r.
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hstates_l_frag") as "[Hl_frac2 Hstates_l_frag]".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hstates_r_frag") as "[Hr_frac2 Hstates_r_frag]".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hdeposits_l") as "[Hdep_t Hdeposits_l]".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hdeposits_r") as "[Hdep_t' Hdeposits_r]".
iDestruct (not_publicly_linked_deposit_l_holds_back_chain_l path tbase Ht with "Hvia Hdep_t")
  as "(_ & Hpath & Hbase)".
iDestruct (not_publicly_linked_deposit_r_holds_back_chain_r path' t'base Ht' with "Hvia' Hdep_t'")
  as "(_ & Hpath' & Hbase')".
iDestruct "Hbase" as "[#Hsec|[_ Hhold]]".
{ iDestruct (states_l_secret_in_l_lookup with "Hstates_l Hsec") as %Hsec.
  by rewrite Hfresh_l in Hsec. }
iDestruct "Hbase'" as "[#Hsec|[_ Hhold']]".
{ iDestruct (states_r_secret_in_r_lookup with "Hstates_r Hsec") as %Hsec.
  by rewrite Hfresh_r in Hsec. }
iDestruct ("Hheld_base" with "Hhold") as "Hheld_base".
iDestruct ("Hheld_base'" with "Hhold'") as "Hheld_base'".
iMod (states_meta_l_set with "Htt") as "[#Hmeta_base _]".
iMod (states_meta_r_set with "Htts") as "[#Hmeta_base' _]".
iCombine "Hl_frac Hl_frac2" as "Hl".
iCombine "Hr_frac Hr_frac2" as "Hr".
iMod (own_update_2 with "Hstates_l Hl") as "[Hstates_l Hl]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t'))
    (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t'))); first by rewrite lookup_fmap Hpltt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_PublicLink. }
iMod (own_update with "Hstates_l") as "[Hstates_l Hl_base]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ tbase
           (● Some (PublicLink t'base) ⋅ ◯ Some (PublicLink t'base)));
    last by apply auth_both_valid.
  by rewrite lookup_insert_ne // lookup_fmap Hfresh_l. }
iMod (own_update_2 with "Hstates_r Hr") as "[Hstates_r Hr]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t))
    (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t))); first by rewrite lookup_fmap Hprtt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_PublicLink. }
iMod (own_update with "Hstates_r") as "[Hstates_r Hr_base]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t'base
           (● Some (PublicLink tbase) ⋅ ◯ Some (PublicLink tbase)));
    last by apply auth_both_valid.
  by rewrite lookup_insert_ne // lookup_fmap Hfresh_r. }
iDestruct "Hl" as "[_ #Hl]". iDestruct "Hr" as "[_ #Hr]".
iDestruct "Hl_base" as "[_ #Hl_base]". iDestruct "Hr_base" as "[_ #Hr_base]".
iAssert (publicly_linked t t') as "#Hlink"; first by iSplit.
iAssert (publicly_linked tbase t'base) as "#Hlink_base"; first by iSplit.
iDestruct ("Hpub_base" with "Hlink_base") as "#Hpub_base".
iDestruct ("Hpub_t" with "Hlink_base Hlink") as "#Hpub_t".
have Hfresh_l' : <[t := PublicLink t']> states_l !! tbase = None
  by rewrite lookup_insert_ne.
have Hfresh_r' : <[t' := PublicLink t]> states_r !! t'base = None
  by rewrite lookup_insert_ne.
iAssert (states_l_deposits
           (<[tbase := PublicLink t'base]> (<[t := PublicLink t']> states_l)))
  with "[Hsl Hheld_l Hdeposits_l Hsl_base Hheld_base]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert // big_sepM_insert_delete. iFrame. }
iAssert (states_r_deposits
           (<[t'base := PublicLink tbase]> (<[t' := PublicLink t]> states_r)))
  with "[Hsr Hheld_r Hdeposits_r Hsr_base Hheld_base']" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert // big_sepM_insert_delete. iFrame. }
iModIntro. iSplitR "Hpath Hpath'"; last by iFrame "#∗".
iModIntro.
iExists (<[tbase := PublicLink t'base]> (<[t := PublicLink t']> states_l)),
        (<[t'base := PublicLink tbase]> (<[t' := PublicLink t]> states_r)).
rewrite /public_inv /states_auth_l /states_auth_r.
iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag Hstates_r Hstates_r_frag".
{ iSplitL "Hstates_l Hstates_l_frag"; last iSplitL "Hstates_r Hstates_r_frag".
  - rewrite /states_auth_l !fmap_insert big_sepM_insert // big_sepM_insert_delete /=. iFrame.
  - rewrite /states_auth_r !fmap_insert big_sepM_insert // big_sepM_insert_delete /=. iFrame.
  - iSplit.
    + rewrite dom_insert_L dom_insert_lookup_L; last by eexists.
      rewrite big_sepS_insert; last by apply not_elem_of_dom. by iFrame "#".
    + rewrite dom_insert_L dom_insert_lookup_L; last by eexists.
      rewrite big_sepS_insert; last by apply not_elem_of_dom. by iFrame "#". }
iSplitL "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite !lookup_insert in Hstates; repeat case_decide; subst.
  + by injection Hstates as <-.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite !lookup_insert in Hstates; repeat case_decide; subst.
  + by injection Hstates as <-.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent_r".
Qed.

Lemma public_lock_PublicLink_l E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  (publicly_linked t t' -∗ PUB⟨t, t'⟩) -∗
  publicly_linked_deposit_l t t' -∗
  publicly_linked_deposit_r t t' -∗
  not_held_back_l t -∗
  not_held_back_r t' -∗
  pending_in_l t t' -∗
  states_token_r t' -∗
  |={E}=> publicly_linked t t' ∗ hidden_by_chain_l t.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hlink_pub Hsl Hsr Hheld_l Hheld_r Hl_frac Htts".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_pending_in_l_lookup with "Hstates_l Hl_frac") as "%Hpltt'".
iPoseProof (states_r_fresh states_r t' with "Hmeta_states_r Htts") as "%Hfresh".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hstates_l_frag") as "[Hl_frac2 Hstates_l_frag]".
iDestruct (big_sepM_delete _ _ t _ Hpltt' with "Hdeposits_l") as "[Hdep_t Hdeposits_l]".
iCombine "Hl_frac Hl_frac2" as "Hl".
iMod (states_meta_r_set with "Htts") as "[#Hmeta_states_t' _]".
iMod (own_update_2 with "Hstates_l Hl") as "[Hstates_l Hl]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t'))
    (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t'))); first by rewrite lookup_fmap Hpltt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_PublicLink. }
iMod (own_update with "Hstates_r") as "[Hstates_r Hr]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t' (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t)));
    last by apply auth_both_valid.
  rewrite lookup_fmap Hfresh //. }
iDestruct "Hl" as "[_ #Hl]". iDestruct "Hr" as "[_ #Hr]".
iAssert (states_l_deposits (<[t := PublicLink t']> states_l))
  with "[Hsl Hheld_l Hdeposits_l]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert_delete. iFrame. }
iAssert (states_r_deposits (<[t' := PublicLink t]> states_r))
  with "[Hsr Hheld_r Hdeposits_r]" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert //. iFrame. }
iDestruct (not_publicly_linked_deposit_l_hidden_by_chain_l with "Hdep_t") as "Hdep_t".
iModIntro. iSplitR "Hdep_t"; last by iFrame "#∗".
iModIntro. iExists (<[t := PublicLink t']> states_l), (<[t' := PublicLink t]> states_r).
rewrite /public_inv /states_auth_l /states_auth_r.
iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag Hstates_r Hstates_r_frag".
{ iSplitL "Hstates_l Hstates_l_frag"; last iSplitL "Hstates_r Hstates_r_frag".
  - rewrite /states_auth_l fmap_insert big_sepM_insert_delete /=. iFrame.
  - rewrite /states_auth_r fmap_insert big_sepM_insert //. iFrame.
  - rewrite (dom_insert_lookup_L states_l) // dom_insert_L big_sepS_insert;
      last by apply not_elem_of_dom.
    iFrame "#". }
iDestruct ("Hlink_pub" with "[]") as "#Hpub_tt'"; first by iFrame "#".
iSplitL "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent_r".
Qed.

Lemma public_lock_PublicLink_r E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  (publicly_linked t t' -∗ PUB⟨t, t'⟩) -∗
  publicly_linked_deposit_l t t' -∗
  publicly_linked_deposit_r t t' -∗
  not_held_back_l t -∗
  not_held_back_r t' -∗
  states_token_l t -∗
  pending_in_r t t' -∗
  |={E}=> publicly_linked t t' ∗ hidden_by_chain_r t'.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hlink_pub Hsl Hsr Hheld_l Hheld_r Htt Hr_frac".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_fresh states_l t with "Hmeta_states_l Htt") as "%Hfresh".
iPoseProof (states_r_pending_in_r_lookup with "Hstates_r Hr_frac") as "%Hprtt'".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hstates_r_frag") as "[Hr_frac2 Hstates_r_frag]".
iDestruct (big_sepM_delete _ _ t' _ Hprtt' with "Hdeposits_r") as "[Hdep_t' Hdeposits_r]".
iMod (states_meta_l_set with "Htt") as "[#Hmeta_states_t _]".
iCombine "Hr_frac Hr_frac2" as "Hr".
iMod (own_update with "Hstates_l") as "[Hstates_l Hl]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t')));
    last by apply auth_both_valid.
  rewrite lookup_fmap Hfresh //. }
iMod (own_update_2 with "Hstates_r Hr") as "[Hstates_r Hr]".
{ apply auth_update.
  eapply (singleton_local_update _ _ _ _ (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t))
    (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t))); first by rewrite lookup_fmap Hprtt' /=.
  etransitivity.
  apply state_core_id_local_update.
  apply state_local_update_lock_PublicLink. }
iDestruct "Hr" as "[_ #Hr]". iDestruct "Hl" as "[_ #Hl]".
iAssert (states_l_deposits (<[t := PublicLink t']> states_l))
  with "[Hsl Hheld_l Hdeposits_l]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert //. iFrame. }
iAssert (states_r_deposits (<[t' := PublicLink t]> states_r))
  with "[Hsr Hheld_r Hdeposits_r]" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert_delete. iFrame. }
iDestruct (not_publicly_linked_deposit_r_hidden_by_chain_r with "Hdep_t'") as "Hdep_t'".
iModIntro. iSplitR "Hdep_t'"; last by iFrame "#∗".
iModIntro. iExists (<[t := PublicLink t']> states_l), (<[t' := PublicLink t]> states_r).
rewrite /public_inv /states_auth_l /states_auth_r.
iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag Hstates_r Hstates_r_frag".
{ iSplitL "Hstates_l Hstates_l_frag"; last iSplitL "Hstates_r Hstates_r_frag".
  - rewrite /states_auth_l fmap_insert big_sepM_insert //. iFrame.
  - rewrite /states_auth_r fmap_insert big_sepM_insert_delete /=. iFrame.
  - rewrite dom_insert_L big_sepS_insert; last by apply not_elem_of_dom.
    rewrite dom_insert_lookup_L //. iFrame "#". }
iDestruct ("Hlink_pub" with "[]") as "#Hpub_tt'"; first by iFrame "#".
iSplitL "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent_r".
Qed.

Lemma public_extend E t t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  (publicly_linked t t' -∗ PUB⟨t, t'⟩) -∗
  publicly_linked_deposit_l t t' -∗
  publicly_linked_deposit_r t t' -∗
  not_held_back_l t -∗
  not_held_back_r t' -∗
  states_token_l t -∗
  states_token_r t' -∗
  |={E}=> publicly_linked t t'.
Proof.
iIntros (HE) "#(_ & _ & Hinv) Hlink_pub Hsl Hsr Hheld_l Hheld_r Htt Htts".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & [Hstates_r Hstates_r_frag] & #Hmeta_states_l & #Hmeta_states_r) &
                  [Hdeposits_l Hdeposits_r] &
                  [HPublicLink_consistent HPublicLink_consistent_r])".
iPoseProof (states_l_fresh states_l t with "Hmeta_states_l Htt") as "%Hfresh_l".
iPoseProof (states_r_fresh states_r t' with "Hmeta_states_r Htts") as "%Hfresh_r".
iMod (states_meta_l_set with "Htt") as "[#Hmeta_states_t _]".
iMod (states_meta_r_set with "Htts") as "[#Hmeta_states_t' _]".
iMod (own_update with "Hstates_l") as "[Hstates_l Hl]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t (● Some (PublicLink t') ⋅ ◯ Some (PublicLink t')));
    last by apply auth_both_valid.
  rewrite lookup_fmap Hfresh_l //. }
iMod (own_update with "Hstates_r") as "[Hstates_r Hr]".
{ apply auth_update_alloc.
  apply (alloc_singleton_local_update _ t' (● Some (PublicLink t) ⋅ ◯ Some (PublicLink t)));
    last by apply auth_both_valid.
  rewrite lookup_fmap Hfresh_r //. }
iDestruct "Hl" as "[_ #Hl]". iDestruct "Hr" as "[_ #Hr]".
iAssert (states_l_deposits (<[t := PublicLink t']> states_l))
  with "[Hsl Hheld_l Hdeposits_l]" as "Hdeposits_l".
{ rewrite /states_l_deposits big_sepM_insert //. iFrame. }
iAssert (states_r_deposits (<[t' := PublicLink t]> states_r))
  with "[Hsr Hheld_r Hdeposits_r]" as "Hdeposits_r".
{ rewrite /states_r_deposits big_sepM_insert //. iFrame. }
iModIntro. iSplitL; last by iFrame "#".
iModIntro. iExists (<[t := PublicLink t']> states_l), (<[t' := PublicLink t]> states_r).
rewrite /public_inv /states_auth_l /states_auth_r.
iFrame. iFrame "#".
iSplitL "Hstates_l Hstates_l_frag Hstates_r Hstates_r_frag".
{ iSplitL "Hstates_l Hstates_l_frag"; last iSplitL "Hstates_r Hstates_r_frag".
  - rewrite /states_auth_l fmap_insert big_sepM_insert //. iFrame.
  - rewrite /states_auth_r fmap_insert big_sepM_insert //. iFrame.
  - rewrite !dom_insert_L !big_sepS_insert; try by apply not_elem_of_dom.
    iFrame "#". }
iDestruct ("Hlink_pub" with "[]") as "#Hpub_tt'"; first by iFrame "#".
iSplitL "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent".
- iIntros (??) "%Hstates".
  rewrite lookup_insert in Hstates; case_decide; subst.
  + by injection Hstates as <-.
  + by iApply "HPublicLink_consistent_r".
Qed.

End StatesUpdates.

Section SealRelease.

Lemma public_TSeal_release_AEnc_holds_back_key_l_fupd E s t k' t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  PUB⟨t, t'⟩ -∗
  seal_release_l (TSeal (TKey AEnc s) t) -∗
  publicly_linked_in_l (TSeal (TKey AEnc s) t) (TSeal k' t') ={E}=∗
  holds_back_key_l t (TKey AEnc s).
Proof.
iIntros (HE) "#(_ & _ & Hinv) #Ht Hseal #Hl".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & Hstates_rest) &
                  [Hpublicly_linked_deposit_l Hpublicly_linked_deposit_r] & Hrest)".
iDestruct (states_l_publicly_linked_in_l_lookup with "Hstates_l Hl") as %Hc.
iDestruct (big_sepM_delete _ _ _ _ Hc with "Hpublicly_linked_deposit_l") as "[[He Hheld] Hothers]".
iAssert (holds_back_key_l t (TKey AEnc s) ∗ states_l_deposits states_l)%I
  with "[He Hheld Hothers Hseal]" as "[Hkey Hpublicly_linked_deposit_l]".
{ rewrite /states_l_deposits (big_sepM_delete _ states_l _ _ Hc).
  iFrame "Hothers Hheld".
  iSimpl in "He"; iSimpl; iDestruct "He" as "[[_ Hseal']|[_ Hkey]]".
  - iDestruct (term_token_disj with "Hseal Hseal'") as %Hdisj; exfalso;
      pose proof (nclose_non_empty (seal_namespace t.@"release")); set_solver.
  - iFrame "Hkey"; iLeft; iFrame "Hseal"; by iLeft. }
iModIntro. iSplitR "Hkey"; last done.
iModIntro. iExists states_l, states_r. iFrame.
Qed.

Lemma public_TSeal_release_AEnc_holds_back_key_r_fupd E s' t' k t :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  PUB⟨t, t'⟩ -∗
  seal_release_r (TSeal (TKey AEnc s') t') -∗
  publicly_linked_in_r (TSeal k t) (TSeal (TKey AEnc s') t') ={E}=∗
  holds_back_key_r t' (TKey AEnc s').
Proof.
iIntros (HE) "#(_ & _ & Hinv) #Ht Hseal #Hl".
iInv "Hinv" as ">(%states_l & %states_r &
                  (Hstates_l & [Hstates_r Hstates_r_frag] & Hstates_rest) &
                  [Hpublicly_linked_deposit_l Hpublicly_linked_deposit_r] & Hrest)".
iDestruct (states_r_publicly_linked_in_r_lookup with "Hstates_r Hl") as %Hc.
iDestruct (big_sepM_delete _ _ _ _ Hc with "Hpublicly_linked_deposit_r") as "[[He Hheld] Hothers]".
iAssert (holds_back_key_r t' (TKey AEnc s') ∗ states_r_deposits states_r)%I
  with "[He Hheld Hothers Hseal]" as "[Hkey Hpublicly_linked_deposit_r]".
{ rewrite /states_r_deposits (big_sepM_delete _ states_r _ _ Hc).
  iFrame "Hothers Hheld".
  iSimpl in "He"; iSimpl; iDestruct "He" as "[[_ Hseal']|[_ Hkey]]".
  - iDestruct (term_token_spec_disj with "Hseal Hseal'") as %Hdisj; exfalso;
      pose proof (nclose_non_empty (seal_namespace t'.@"release")); set_solver.
  - iFrame "Hkey"; iLeft; iFrame "Hseal"; by iLeft. }
iModIntro. iSplitR "Hkey"; last done.
iModIntro. iExists states_l, states_r. iFrame.
Qed.

Lemma public_TSeal_release_SEnc_holds_back_key_l_fupd E s t k' t' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  PUB⟨t, t'⟩ -∗
  seal_release_l (TSeal (TKey SEnc s) t) -∗
  publicly_linked_in_l (TSeal (TKey SEnc s) t) (TSeal k' t') ={E}=∗
  holds_back_key_l t (TKey SEnc s).
Proof.
iIntros (HE) "#(_ & _ & Hinv) #Ht Hseal #Hl".
iInv "Hinv" as ">(%states_l & %states_r &
                  ([Hstates_l Hstates_l_frag] & Hstates_rest) &
                  [Hpublicly_linked_deposit_l Hpublicly_linked_deposit_r] & Hrest)".
iDestruct (states_l_publicly_linked_in_l_lookup with "Hstates_l Hl") as %Hc.
iDestruct (big_sepM_delete _ _ _ _ Hc with "Hpublicly_linked_deposit_l") as "[[He Hheld] Hothers]".
iAssert (holds_back_key_l t (TKey SEnc s) ∗ states_l_deposits states_l)%I
  with "[He Hheld Hothers Hseal]" as "[Hkey Hpublicly_linked_deposit_l]".
{ rewrite /states_l_deposits (big_sepM_delete _ states_l _ _ Hc).
  iFrame "Hothers Hheld".
  iSimpl in "He"; iSimpl; iDestruct "He" as "[[_ Hseal']|[_ Hkey]]".
  - iDestruct (term_token_disj with "Hseal Hseal'") as %Hdisj; exfalso;
      pose proof (nclose_non_empty (seal_namespace t.@"release")); set_solver.
  - iFrame "Hkey"; iLeft; iFrame "Hseal"; by iLeft. }
iModIntro. iSplitR "Hkey"; last done.
iModIntro. iExists states_l, states_r. iFrame.
Qed.

Lemma public_TSeal_release_SEnc_holds_back_key_r_fupd E s' t' k t :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  PUB⟨t, t'⟩ -∗
  seal_release_r (TSeal (TKey SEnc s') t') -∗
  publicly_linked_in_r (TSeal k t) (TSeal (TKey SEnc s') t') ={E}=∗
  holds_back_key_r t' (TKey SEnc s').
Proof.
iIntros (HE) "#(_ & _ & Hinv) #Ht Hseal #Hl".
iInv "Hinv" as ">(%states_l & %states_r &
                  (Hstates_l & [Hstates_r Hstates_r_frag] & Hstates_rest) &
                  [Hpublicly_linked_deposit_l Hpublicly_linked_deposit_r] & Hrest)".
iDestruct (states_r_publicly_linked_in_r_lookup with "Hstates_r Hl") as %Hc.
iDestruct (big_sepM_delete _ _ _ _ Hc with "Hpublicly_linked_deposit_r") as "[[He Hheld] Hothers]".
iAssert (holds_back_key_r t' (TKey SEnc s') ∗ states_r_deposits states_r)%I
  with "[He Hheld Hothers Hseal]" as "[Hkey Hpublicly_linked_deposit_r]".
{ rewrite /states_r_deposits (big_sepM_delete _ states_r _ _ Hc).
  iFrame "Hothers Hheld".
  iSimpl in "He"; iSimpl; iDestruct "He" as "[[_ Hseal']|[_ Hkey]]".
  - iDestruct (term_token_spec_disj with "Hseal Hseal'") as %Hdisj; exfalso;
      pose proof (nclose_non_empty (seal_namespace t'.@"release")); set_solver.
  - iFrame "Hkey"; iLeft; iFrame "Hseal"; by iLeft. }
iModIntro. iSplitR "Hkey"; last done.
iModIntro. iExists states_l, states_r. iFrame.
Qed.

End SealRelease.

End PublicUpdates.
