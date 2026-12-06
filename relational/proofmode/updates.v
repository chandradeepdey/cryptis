(** Shortcuts for the ghost state updates of [core/public/updates.v], from
  the tokens of fresh terms.  The right hand side lemmas are the same, on
  the specification side.

  - [holds_back_chain_secret_l] and [holds_back_chain_nonce_l] build the
    chain that keeps a term hidden, from the tokens of the parts on the
    chain down to a secret term or a nonce.
  - [public_secret_nonce_l] makes a nonce secret, [public_secret_chain_l] a
    term hidden by a chain, after recording the chain on the term's token,
    and [public_secret_step_l] a term built on a secret one, such as a key
    on its seed: [is_immediate_subterm_aenc_key] and
    [is_immediate_subterm_sign_key].
  - [public_link] links two terms hidden by chains, after recording the
    chains on the terms' tokens.
  - [public_publish] makes two terms public and related.  [public_seal] does
    the same for ciphertexts, [public_seal_held] for ciphertexts that hold
    their keys back, and [public_seal_senc] for ciphertexts under symmetric
    keys. *)

From reloc Require Import reloc.
From cryptis Require Import cryptis.
From cryptis.hyper.core Require Import minted_spec term_meta_spec public.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Updates.

Context `{!relocG Σ, !publicGS Σ}.

Implicit Types (t tsub tsup tbase t'sub t'sup t'base : term) (E : coPset).

#[local] Lemma public_token_l_holds_back_l t tsub :
  public_token_l tsub -∗ holds_back_l t tsub.
Proof.
iIntros "tok". iDestruct (public_token_l_split with "tok") as "(_ & _ & held & _)".
rewrite /not_held_back_l /holds_back_l.
rewrite (term_token_difference _ (↑(home_of_term tsub).2.@"held".@t));
  last solve_ndisj.
by iDestruct "held" as "[$ _]".
Qed.

#[local] Lemma public_token_r_holds_back_r t' t'sub :
  public_token_r t'sub -∗ holds_back_r t' t'sub.
Proof.
iIntros "tok". iDestruct (public_token_r_split with "tok") as "(_ & _ & held & _)".
rewrite /not_held_back_r /holds_back_r.
rewrite (term_token_spec_difference _ (↑(home_of_term t'sub).2.@"held".@t'));
  last solve_ndisj.
by iDestruct "held" as "[$ _]".
Qed.

Lemma holds_back_chain_secret_l t path tbase :
  subterm_path t path tbase →
  ([∗ list] t1 ∈ path, public_token_l t1) -∗
  secret_in_l tbase -∗
  holds_back_chain_l t path tbase.
Proof.
iIntros (Hpath) "Htoks #Hsec".
iSplit; first done. iSplitL "Htoks"; last by iLeft.
iApply (big_sepL_impl with "Htoks").
iIntros "!>" (? t1 _) "tok". by iApply public_token_l_holds_back_l.
Qed.

Lemma holds_back_chain_secret_r t' path t'base :
  subterm_path t' path t'base →
  ([∗ list] t1' ∈ path, public_token_r t1') -∗
  secret_in_r t'base -∗
  holds_back_chain_r t' path t'base.
Proof.
iIntros (Hpath) "Htoks #Hsec".
iSplit; first done. iSplitL "Htoks"; last by iLeft.
iApply (big_sepL_impl with "Htoks").
iIntros "!>" (? t1' _) "tok". by iApply public_token_r_holds_back_r.
Qed.

Lemma holds_back_chain_nonce_l t path tbase :
  is_nonce tbase →
  subterm_path t path tbase →
  ([∗ list] t1 ∈ path, public_token_l t1) -∗
  public_token_l tbase -∗
  holds_back_chain_l t path tbase.
Proof.
iIntros (Hn Hpath) "Htoks Hbase".
iSplit; first done. iSplitL "Htoks".
- iApply (big_sepL_impl with "Htoks").
  iIntros "!>" (? t1 _) "tok". by iApply public_token_l_holds_back_l.
- iRight. iSplitR; first by iLeft. by iApply public_token_l_holds_back_l.
Qed.

Lemma holds_back_chain_nonce_r t' path t'base :
  is_nonce t'base →
  subterm_path t' path t'base →
  ([∗ list] t1' ∈ path, public_token_r t1') -∗
  public_token_r t'base -∗
  holds_back_chain_r t' path t'base.
Proof.
iIntros (Hn Hpath) "Htoks Hbase".
iSplit; first done. iSplitL "Htoks".
- iApply (big_sepL_impl with "Htoks").
  iIntros "!>" (? t1' _) "tok". by iApply public_token_r_holds_back_r.
- iRight. iSplitR; first by iLeft. by iApply public_token_r_holds_back_r.
Qed.

Lemma public_secret_nonce_l E t :
  is_nonce t →
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  term_token t ⊤ ={E}=∗
  secret_in_l t ∗ term_token t (⊤ ∖ ↑hypercryptisN).
Proof.
iIntros (Ht HE) "#ctx tok".
iDestruct (term_token_split_l with "tok") as "(tok & _ & _ & $)";
  first by move: Ht => /is_nonceP [? ->].
iDestruct (public_token_l_split with "tok") as "(states & _ & _)".
iApply (public_secret_l _ HE with "ctx [] states"). by iLeft.
Qed.

Lemma public_secret_nonce_r E t' :
  is_nonce t' →
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  term_token_spec t' ⊤ ={E}=∗
  secret_in_r t' ∗ term_token_spec t' (⊤ ∖ ↑hypercryptisN).
Proof.
iIntros (Ht HE) "#ctx tok".
iDestruct (term_token_spec_split_r with "tok") as "(tok & _ & _ & $)";
  first by move: Ht => /is_nonceP [? ->].
iDestruct (public_token_r_split with "tok") as "(states & _ & _)".
iApply (public_secret_r _ HE with "ctx [] states"). by iLeft.
Qed.

Lemma is_immediate_subterm_aenc_key (sk : aenc_key) :
  is_immediate_subterm (seed_of_aenc_key sk) sk.
Proof. rewrite [term_of_aenc_key]unlock. exact: SubtermKey. Qed.

Lemma is_immediate_subterm_sign_key (sk : sign_key) :
  is_immediate_subterm (seed_of_sign_key sk) sk.
Proof. rewrite [term_of_sign_key]unlock. exact: SubtermKey. Qed.

Lemma public_secret_chain_l E {t path tbase} :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  holds_back_chain_l t path tbase -∗
  public_token_l t ={E}=∗
  secret_in_l t.
Proof.
iIntros (HE) "#ctx chain tok".
iDestruct (public_token_l_split with "tok") as "(states & holds & _)".
iMod (holds_meta_l_set _ path tbase with "holds") as "#meta".
iApply (public_secret_l _ HE with "ctx [chain] states").
iRight. iExists path, tbase. by iFrame "chain meta".
Qed.

Lemma public_secret_step_l E t tsup :
  is_immediate_subterm t tsup →
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  secret_in_l t -∗
  public_token_l tsup ={E}=∗
  secret_in_l tsup.
Proof.
iIntros (Hsup HE) "#ctx #sec tok".
iApply (public_secret_chain_l HE with "ctx [] tok").
by iApply (holds_back_chain_secret_l (SubtermPathOne Hsup) with "[] sec").
Qed.

Lemma public_secret_chain_r E {t' path t'base} :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  holds_back_chain_r t' path t'base -∗
  public_token_r t' ={E}=∗
  secret_in_r t'.
Proof.
iIntros (HE) "#ctx chain tok".
iDestruct (public_token_r_split with "tok") as "(states & holds & _)".
iMod (holds_meta_r_set _ path t'base with "holds") as "#meta".
iApply (public_secret_r _ HE with "ctx [chain] states").
iRight. iExists path, t'base. by iFrame "chain meta".
Qed.

Lemma public_secret_step_r E t' t'sup :
  is_immediate_subterm t' t'sup →
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  secret_in_r t' -∗
  public_token_r t'sup ={E}=∗
  secret_in_r t'sup.
Proof.
iIntros (Hsup HE) "#ctx #sec tok".
iApply (public_secret_chain_r HE with "ctx [] tok").
by iApply (holds_back_chain_secret_r (SubtermPathOne Hsup) with "[] sec").
Qed.

Lemma public_link E {t t' path tbase path' t'base} :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  holds_back_chain_l t path tbase -∗
  holds_back_chain_r t' path' t'base -∗
  public_token_l t -∗
  public_token_r t' ={E}=∗
  linked t t'.
Proof.
iIntros (HE) "#ctx chain chain' tok tok'".
iDestruct (public_token_l_split with "tok") as "(states & holds & _)".
iDestruct (public_token_r_split with "tok'") as "(states' & holds' & _)".
iMod (holds_meta_l_set _ path tbase with "holds") as "#meta".
iMod (holds_meta_r_set _ path' t'base with "holds'") as "#meta'".
by iMod (linked_extend _ _ _ _ _ _ HE
           with "ctx chain meta chain' meta' states states'") as "($ & _ & _)".
Qed.

Lemma public_publish E {t t'} :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  □ (publicly_linked t t' -∗ PUB⟨t, t'⟩) -∗
  publicly_linked_in_l_deposit t t' -∗
  publicly_linked_in_r_deposit t t' -∗
  public_token_l t -∗
  public_token_r t' ={E}=∗
  publicly_linked t t' ∗ PUB⟨t, t'⟩.
Proof.
iIntros (HE) "#ctx #wand pl pr tok tok'".
iDestruct (public_token_l_split with "tok") as "(states & _ & held & _)".
iDestruct (public_token_r_split with "tok'") as "(states' & _ & held' & _)".
iMod (public_extend t t' HE with "ctx wand pl pr held held' states states'") as "#link".
iModIntro. iSplit => //. by iApply "wand".
Qed.

Lemma public_seal E k k' t t' Ek Ek' :
  ↑cryptisN ⊆ E →
  ↑seal_namespace t ⊆ Ek →
  ↑seal_namespace t' ⊆ Ek' →
  hypercryptis_ctx -∗
  □ (publicly_linked (TSeal k t) (TSeal k' t') -∗ PUB⟨TSeal k t, TSeal k' t'⟩) -∗
  (seal_release_l (TSeal k t) -∗ seal_release_r (TSeal k' t') -∗
   publicly_linked_in_l_deposit (TSeal k t) (TSeal k' t') ∗
   publicly_linked_in_r_deposit (TSeal k t) (TSeal k' t')) -∗
  never_sealed_under_l k Ek -∗
  never_sealed_under_r k' Ek' ={E}=∗
  publicly_linked (TSeal k t) (TSeal k' t') ∗
  PUB⟨TSeal k t, TSeal k' t'⟩ ∗
  never_sealed_under_l k (Ek ∖ ↑seal_namespace t) ∗
  never_sealed_under_r k' (Ek' ∖ ↑seal_namespace t').
Proof.
iIntros (HE sub sub') "#ctx #wand hidden ns ns'".
rewrite (never_sealed_under_l_split k sub) (never_sealed_under_r_split k' sub').
iDestruct "ns" as "[tok $]". iDestruct "ns'" as "[tok' $]".
iDestruct (public_token_l_split with "tok") as "(states & _ & held & rel)".
iDestruct (public_token_r_split with "tok'") as "(states' & _ & held' & rel')".
iDestruct ("hidden" with "rel rel'") as "[pl pr]".
iMod (public_extend _ _ HE with "ctx wand pl pr held held' states states'") as "#link".
iModIntro. iSplit => //. by iApply "wand".
Qed.

Lemma public_seal_held E k k' t t' Ek Ek' :
  ↑cryptisN ⊆ E →
  ↑seal_namespace t ⊆ Ek →
  ↑seal_namespace t' ⊆ Ek' →
  hypercryptis_ctx -∗
  □ (publicly_linked (TSeal k t) (TSeal k' t') -∗ PUB⟨TSeal k t, TSeal k' t'⟩) -∗
  publicly_linked_in_l_deposit (TSeal k t) (TSeal k' t') -∗
  publicly_linked_in_r_deposit (TSeal k t) (TSeal k' t') -∗
  never_sealed_under_l k Ek -∗
  never_sealed_under_r k' Ek' ={E}=∗
  publicly_linked (TSeal k t) (TSeal k' t') ∗
  PUB⟨TSeal k t, TSeal k' t'⟩ ∗
  never_sealed_under_l k (Ek ∖ ↑seal_namespace t) ∗
  never_sealed_under_r k' (Ek' ∖ ↑seal_namespace t') ∗
  seal_release_l (TSeal k t) ∗ seal_release_r (TSeal k' t').
Proof.
iIntros (HE sub sub') "#ctx #wand pl pr ns ns'".
rewrite (never_sealed_under_l_split k sub) (never_sealed_under_r_split k' sub').
iDestruct "ns" as "[tok $]". iDestruct "ns'" as "[tok' $]".
iDestruct (public_token_l_split with "tok") as "(states & _ & held & $)".
iDestruct (public_token_r_split with "tok'") as "(states' & _ & held' & $)".
iMod (public_extend _ _ HE with "ctx wand pl pr held held' states states'") as "#link".
iModIntro. iSplit => //. by iApply "wand".
Qed.

Lemma public_seal_senc E (k k' : senc_key) (N : namespace) t t' Ek Ek' :
  ↑cryptisN ⊆ E →
  ↑seal_namespace (Spec.tag (Tag N) t) ⊆ Ek →
  ↑seal_namespace (Spec.tag (Tag N) t') ⊆ Ek' →
  hypercryptis_ctx -∗
  minted k -∗ minted_spec k' -∗ minted t -∗ minted_spec t' -∗
  linked (k : term) (k' : term) -∗
  PUB⟨t, t'⟩ ∨ secret_in_l k ∧ secret_in_r k' -∗
  never_sealed_under_l k Ek -∗
  never_sealed_under_r k' Ek' ={E}=∗
  PUB⟨Spec.enc k (Tag N) t, Spec.enc k' (Tag N) t'⟩ ∗
  publicly_linked (Spec.enc k (Tag N) t) (Spec.enc k' (Tag N) t') ∗
  never_sealed_under_l k (Ek ∖ ↑seal_namespace (Spec.tag (Tag N) t)) ∗
  never_sealed_under_r k' (Ek' ∖ ↑seal_namespace (Spec.tag (Tag N) t')).
Proof.
move=> HE sub sub'. rewrite /Spec.enc (senc_key_TKey k) (senc_key_TKey k').
iIntros "#ctx #mk #mk' #mt #mt' #Hl #Hcase ns ns'".
iMod (public_seal _ _ HE sub sub' with "ctx [] [] ns ns'") as "(#Hpl & #Hpub & $ & $)";
  last by iFrame "#".
- iIntros "!> #Hpl". rewrite public_TSeal. iRight.
  rewrite minted_TSeal minted_spec_TSeal minted_tag minted_spec_tag.
  iSplit; first by iSplit. iSplit; first by iSplit. iSplit; first done.
  iLeft. by iSplit.
- iIntros "rel rel'". iSplitL "rel"; iLeft; iFrame.
  all: iDestruct "Hcase" as "[Ht|[Hs Hs']]"; [|by iRight].
  all: iLeft; rewrite public_tag; by iSplit.
Qed.

End Updates.
