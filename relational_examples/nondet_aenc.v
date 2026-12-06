(** * Nondeterministic public-key encryption

[nondet_aenc] encrypts a fresh nonce together with the plaintext, so that
equal plaintexts give different ciphertexts.  Callers never see the nonce.

- [Programs]: encryption, decryption, and what they compute on terms.
- [Receipts]: what encrypting leaves to the caller before and after sealing,
  keeping the nonce hidden and the ciphertext's release token.
- [Specs]: encrypting, sealing a pair of ciphertexts, and releasing their
  nonces and key tokens once the plaintexts are public.
- [Decryption]: decryption is pure. *)

From cryptis Require Import lib cryptis primitives.
From reloc Require Import reloc.
From cryptis.hyper Require Import lib.
From cryptis.hyper.core Require Import minted_spec term_meta_spec public.
From cryptis.hyper.primitives Require Import simple with_cryptis.
From cryptis.hyper Require Import proofmode.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Programs.

Definition nondet_aenc : val := λ: "pk" "N" "t",
  aenc "pk" "N" (tuple (mk_nonce #()) "t").

Definition nondet_adec : val := λ: "sk" "N" "c",
  match: adec "sk" "N" "c" with
    SOME "pl" =>
    match: untuple "pl" with
      SOME "p" => SOME (Snd "p")
    | NONE => NONE
    end
  | NONE => NONE
  end.

Definition nondet_open k N c : option term :=
  match Spec.dec k N c with
  | Some pl => match Spec.untuple pl with Some p => Some p.2 | None => None end
  | None => None
  end.

Lemma nondet_open_enc (sk : aenc_key) N n t :
  nondet_open sk N (Spec.enc (Spec.pkey sk) N (TPair n t)) = Some t.
Proof. by rewrite /nondet_open Spec.dec_aenc_key. Qed.

Lemma twp_nondet_adec `{!heapGS Σ} E k N c Ψ :
  Ψ (repr (nondet_open k N c)) ⊢
  WP nondet_adec k N c @ E [{ Ψ }].
Proof.
iIntros "post". rewrite /nondet_adec /adec /nondet_open. wp_pures.
wp_apply twp_dec. case: Spec.dec => [pl|] /=; wp_pures; last by iApply "post".
wp_apply twp_untuple. case: Spec.untuple => [[n t]|] /=; by wp_pures.
Qed.

End Programs.

Section NondetAenc.

Context `{!relocG Σ, !publicGS Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types (sk : aenc_key) (k p t : term) (N : namespace).

Section Receipts.

Definition nondet_unsealed_l N p m : iProp :=
  ∃ n,
    ⌜is_nonce n⌝ ∗
    ⌜p = Spec.tag (Tag N) (TPair n m)⌝ ∗
    minted n ∗
    holds_back_chain_l p [TPair n m] n ∗
    states_token_l p ∗
    holds_token_l p ∗
    not_held_back_l p ∗
    states_token_l n ∗
    term_token n (↑termN.@"held" ∖ ↑termN.@"held".@p).

Definition nondet_unsealed_r N p' m' : iProp :=
  ∃ n',
    ⌜is_nonce n'⌝ ∗
    ⌜p' = Spec.tag (Tag N) (TPair n' m')⌝ ∗
    minted_spec n' ∗
    holds_back_chain_r p' [TPair n' m'] n' ∗
    states_token_r p' ∗
    holds_token_r p' ∗
    not_held_back_r p' ∗
    states_token_r n' ∗
    term_token_spec n' (↑termN.@"held" ∖ ↑termN.@"held".@p').

#[global] Instance nondet_unsealed_l_timeless N p m :
  Timeless (nondet_unsealed_l N p m).
Proof. rewrite /nondet_unsealed_l. apply _. Qed.

#[global] Instance nondet_unsealed_r_timeless N p' m' :
  Timeless (nondet_unsealed_r N p' m').
Proof. rewrite /nondet_unsealed_r. apply _. Qed.

Definition nondet_receipt_l sk N p p' m : iProp :=
  ∃ n,
    ⌜is_nonce n⌝ ∗
    ⌜p = Spec.tag (Tag N) (TPair n m)⌝ ∗
    minted n ∗
    holds_meta_l p [TPair n m] n ∗
    pending_in_l p p' ∗
    not_held_back_l p ∗
    states_token_l n ∗
    term_token n (↑termN.@"held" ∖ ↑termN.@"held".@p) ∗
    seal_release_l (TSeal (Spec.pkey sk) p).

Definition nondet_receipt_r sk' N p p' m' : iProp :=
  ∃ n',
    ⌜is_nonce n'⌝ ∗
    ⌜p' = Spec.tag (Tag N) (TPair n' m')⌝ ∗
    minted_spec n' ∗
    holds_meta_r p' [TPair n' m'] n' ∗
    pending_in_r p p' ∗
    not_held_back_r p' ∗
    states_token_r n' ∗
    term_token_spec n' (↑termN.@"held" ∖ ↑termN.@"held".@p') ∗
    seal_release_r (TSeal (Spec.pkey sk') p').

#[global] Instance nondet_receipt_l_timeless sk N p p' m :
  Timeless (nondet_receipt_l sk N p p' m).
Proof. rewrite /nondet_receipt_l. apply _. Qed.

#[global] Instance nondet_receipt_r_timeless sk' N p p' m' :
  Timeless (nondet_receipt_r sk' N p p' m').
Proof. rewrite /nondet_receipt_r. apply _. Qed.

End Receipts.

Section Specs.

Lemma refines_nondet_aenc_l K e sk N m Ψ :
  hypercryptis_ctx -∗
  minted sk -∗
  minted m -∗
  (∀ p,
     ⌜nondet_open sk (Tag N) (TSeal (Spec.pkey sk) p) = Some m⌝ -∗
     nondet_unsealed_l N p m -∗
     term_token (TSeal (Spec.pkey sk) p) ⊤ -∗
     REL fill K (TSeal (Spec.pkey sk) p : expr) << e : Ψ) -∗
  REL fill K (nondet_aenc (Spec.pkey sk) (Tag N) m) << e : Ψ.
Proof.
iIntros "#ctx #mint_sk #mint_m post".
iAssert (minted (Spec.pkey sk)) as "#mint_pk"; first by rewrite minted_pkey.
rewrite /nondet_aenc. rel_pures_l.
rel_apply_l (refines_mk_nonce_l _ _ (λ n, {[n; TPair n m; Spec.tag (Tag N) (TPair n m);
  Spec.enc (Spec.pkey sk) (Tag N) (TPair n m)]}) with "ctx").
{ iIntros (t). rewrite big_sepS_forall. iIntros (t' Ht').
  set_unfold in Ht'. destruct_or? Ht'; subst t'; solve_minted_iff_elem. }
iIntros (n) "%Hn #mint_n Htt".
split_term_tokens.
iDestruct "Htt" as "(((tt_n & tt_pl) & tt_tg) & tt_c)".
iDestruct (term_token_split_l with "tt_n") as "(tt_n & _ & _)"; first solve_not_TSeal.
iDestruct (term_token_split_l with "tt_pl") as "(tt_pl & _ & _)"; first solve_not_TSeal.
iDestruct (term_token_split_l with "tt_tg") as "(tt_tg & _ & _)"; first solve_not_TSeal.
iDestruct (public_token_l_split with "tt_n") as "(st_n & _ & held_n & _)".
iDestruct (public_token_l_split with "tt_pl") as "(_ & _ & held_pl & _)".
iDestruct (public_token_l_split with "tt_tg") as "(st_tg & holds_tg & held_tg & _)".
case/is_nonceP: (Hn) => a En. subst n.
set pl := TPair (TNonce a) m. set tg := Spec.tag (Tag N) pl.
iAssert (holds_back_l tg (TNonce a) ∗
         term_token (TNonce a) (↑termN.@"held" ∖ ↑termN.@"held".@tg))%I
  with "[held_n]" as "[hold_n rest_n]".
{ rewrite /not_held_back_l /holds_back_l /=.
  rewrite -(term_token_difference _ (↑termN.@"held".@tg) (↑termN.@"held")); [done | solve_ndisj]. }
iAssert (holds_back_l tg pl) with "[held_pl]" as "hold_pl".
{ rewrite /pl /not_held_back_l /holds_back_l /=.
  iApply (term_token_drop with "held_pl"). solve_ndisj. }
rel_apply_l refines_tuple_l. rel_apply_l refines_aenc'_l.
iApply ("post" $! tg with "[] [-tt_c] tt_c").
- iPureIntro. exact: nondet_open_enc.
- iExists (TNonce a). iFrame "mint_n st_tg holds_tg held_tg st_n rest_n".
  iSplitR; first done.
  rewrite /holds_back_chain_l /=. iSplitR.
  + iPureIntro. apply: SubtermPathStep;
      [solve_immediate_subterm | apply: SubtermPathOne; solve_immediate_subterm].
  + iSplitL "hold_pl"; first by iFrame. iRight. iFrame. by iLeft.
Qed.

Lemma refines_nondet_aenc_r K e sk' N m' Ψ :
  hypercryptis_ctx -∗
  minted_spec sk' -∗
  minted_spec m' -∗
  (∀ p',
     ⌜nondet_open sk' (Tag N) (TSeal (Spec.pkey sk') p') = Some m'⌝ -∗
     nondet_unsealed_r N p' m' -∗
     term_token_spec (TSeal (Spec.pkey sk') p') ⊤ -∗
     REL e << fill K (TSeal (Spec.pkey sk') p' : expr) : Ψ) -∗
  REL e << fill K (nondet_aenc (Spec.pkey sk') (Tag N) m') : Ψ.
Proof.
iIntros "#ctx #mint_sk' #mint_m' post".
iAssert (minted_spec (Spec.pkey sk')) as "#mint_pk'"; first by rewrite minted_spec_pkey.
rewrite /nondet_aenc. rel_pures_r.
rel_apply_r (refines_mk_nonce_r _ _ (λ n', {[n'; TPair n' m'; Spec.tag (Tag N) (TPair n' m');
  Spec.enc (Spec.pkey sk') (Tag N) (TPair n' m')]}) with "ctx").
{ iIntros (t). rewrite big_sepS_forall. iIntros (t' Ht').
  set_unfold in Ht'. destruct_or? Ht'; subst t'; solve_minted_iff_elem. }
iIntros (n') "%Hn' #mint_n' Htts".
split_term_tokens.
iDestruct "Htts" as "(((tts_n & tts_pl) & tts_tg) & tts_c)".
iDestruct (term_token_spec_split_r with "tts_n") as "(tts_n & _ & _)"; first solve_not_TSeal.
iDestruct (term_token_spec_split_r with "tts_pl") as "(tts_pl & _ & _)"; first solve_not_TSeal.
iDestruct (term_token_spec_split_r with "tts_tg") as "(tts_tg & _ & _)"; first solve_not_TSeal.
iDestruct (public_token_r_split with "tts_n") as "(st_n' & _ & held_n' & _)".
iDestruct (public_token_r_split with "tts_pl") as "(_ & _ & held_pl' & _)".
iDestruct (public_token_r_split with "tts_tg") as "(st_tg' & holds_tg' & held_tg' & _)".
case/is_nonceP: (Hn') => a' En'. subst n'.
set pl' := TPair (TNonce a') m'. set tg' := Spec.tag (Tag N) pl'.
iAssert (holds_back_r tg' (TNonce a') ∗
         term_token_spec (TNonce a') (↑termN.@"held" ∖ ↑termN.@"held".@tg'))%I
  with "[held_n']" as "[hold_n' rest_n']".
{ rewrite /not_held_back_r /holds_back_r /=.
  rewrite -(term_token_spec_difference _ (↑termN.@"held".@tg') (↑termN.@"held"));
    [done | solve_ndisj]. }
iAssert (holds_back_r tg' pl') with "[held_pl']" as "hold_pl'".
{ rewrite /pl' /not_held_back_r /holds_back_r /=.
  iApply (term_token_spec_drop with "held_pl'"). solve_ndisj. }
rel_apply_r refines_tuple_r. rel_apply_r refines_aenc'_r.
iApply ("post" $! tg' with "[] [-tts_c] tts_c").
- iPureIntro. exact: nondet_open_enc.
- iExists (TNonce a'). iFrame "mint_n' st_tg' holds_tg' held_tg' st_n' rest_n'".
  iSplitR; first done.
  rewrite /holds_back_chain_r /=. iSplitR.
  + iPureIntro. apply: SubtermPathStep;
      [solve_immediate_subterm | apply: SubtermPathOne; solve_immediate_subterm].
  + iSplitL "hold_pl'"; first by iFrame. iRight. iFrame. by iLeft.
Qed.

Lemma nondet_seal E sk sk' N p p' m m' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  minted sk -∗ minted_spec sk' -∗
  publicly_linked (Spec.pkey sk) (Spec.pkey sk') -∗
  linked (sk : term) (sk' : term) -∗
  minted m -∗ minted_spec m' -∗
  nondet_unsealed_l N p m -∗
  nondet_unsealed_r N p' m' -∗
  never_sealed_under_l (Spec.pkey sk) (↑seal_namespace p) -∗
  never_sealed_under_r (Spec.pkey sk') (↑seal_namespace p') -∗
  holds_back_key_l p (Spec.pkey sk) -∗
  holds_back_key_r p' (Spec.pkey sk') ={E}=∗
  nondet_receipt_l sk N p p' m ∗
  nondet_receipt_r sk' N p p' m' ∗
  publicly_linked (TSeal (Spec.pkey sk) p) (TSeal (Spec.pkey sk') p') ∗
  PUB⟨TSeal (Spec.pkey sk) p, TSeal (Spec.pkey sk') p'⟩.
Proof.
iIntros (HE) "#ctx #mint_sk #mint_sk' #link_pk #link_sk #mint_m #mint_m'".
iIntros "(%n & %Hn & -> & #mint_n & chain & st_p & holds_p & held_p & st_n & rest_n)".
iIntros "(%n' & %Hn' & -> & #mint_n' & chain' & st_p' & holds_p' & held_p' & st_n' & rest_n')".
iIntros "seal seal' hold_p hold_p'".
set pl := TPair n m. set tg := Spec.tag (Tag N) pl.
set pl' := TPair n' m'. set tg' := Spec.tag (Tag N) pl'.
iAssert (minted (Spec.pkey sk)) as "#mint_pk"; first by rewrite minted_pkey.
iAssert (minted_spec (Spec.pkey sk')) as "#mint_pk'"; first by rewrite minted_spec_pkey.
iAssert (minted tg) as "#mint_tg"; first by rewrite /tg minted_tag /pl minted_TPair; iSplit.
iAssert (minted_spec tg') as "#mint_tg'";
  first by rewrite /tg' minted_spec_tag /pl' minted_spec_TPair; iSplit.
iMod (holds_meta_l_set _ [TPair n m] n with "holds_p") as "#rec".
iMod (holds_meta_r_set _ [TPair n' m'] n' with "holds_p'") as "#rec'".
iMod (linked_extend (E:=E) tg tg' _ _ _ _ HE with "ctx chain rec chain' rec' st_p st_p'")
  as "(#link_tg & pend & pend')".
iMod (public_seal_held (t:=tg) (t':=tg') (Ek:=↑seal_namespace tg)
        (Ek':=↑seal_namespace tg') (Spec.pkey sk) (Spec.pkey sk') HE ltac:(done) ltac:(done)
        with "ctx [] [hold_p] [hold_p'] seal seal'")
  as "(#link_c & #pub_c & _ & _ & rel & rel')".
{ iIntros "!> #Hpl". rewrite public_TSeal. iRight.
  rewrite minted_TSeal minted_spec_TSeal.
  iSplit; first by iSplit. iSplit; first by iSplit. iSplit; first done.
  iLeft. iSplit; first by iApply publicly_linked_linked.
  rewrite !Spec.aenc_key_pkey. iModIntro. by iRight. }
{ rewrite !Spec.aenc_key_pkey /publicly_linked_in_l_deposit /=. iRight. iFrame.
  iDestruct "link_sk" as "[Hl _]". rewrite [term_of_aenc_key]unlock.
  case: (sk) => s /=. by iExists _. }
{ rewrite !Spec.aenc_key_pkey /publicly_linked_in_r_deposit /=. iRight. iFrame.
  iDestruct "link_sk" as "[_ Hl]". rewrite [term_of_aenc_key]unlock.
  case: (sk') => s' /=. by iExists _. }
iModIntro. iFrame "#". iSplitL "pend held_p st_n rest_n rel"; by iFrame "∗#%".
Qed.

Lemma nondet_release E sk sk' N p p' m m' :
  ↑cryptisN ⊆ E →
  hypercryptis_ctx -∗
  nondet_receipt_l sk N p p' m -∗
  nondet_receipt_r sk' N p p' m' -∗
  publicly_linked (TSeal (Spec.pkey sk) p) (TSeal (Spec.pkey sk') p') -∗
  PUB⟨m, m'⟩ ={E}=∗
  ∃ n n',
    ⌜p = Spec.tag (Tag N) (TPair n m)⌝ ∗
    ⌜p' = Spec.tag (Tag N) (TPair n' m')⌝ ∗
    PUB⟨n, n'⟩ ∗
    holds_back_key_l p (Spec.pkey sk) ∗
    holds_back_key_r p' (Spec.pkey sk').
Proof.
iIntros (HE) "#ctx (%n & %Hn & -> & #mint_n & #rec & pend & held & st_n & rest_n & rel)".
iIntros "(%n' & %Hn' & -> & #mint_n' & #rec' & pend' & held' & st_n' & rest_n' & rel')".
iIntros "#[link_cl link_cr] #pub_m".
case/is_nonceP: (Hn) => a En. case/is_nonceP: (Hn') => a' En'. subst n n'.
set pl := TPair (TNonce a) m. set tg := Spec.tag (Tag N) pl.
set pl' := TPair (TNonce a') m'. set tg' := Spec.tag (Tag N) pl'.
iAssert (□ (publicly_linked (TNonce a) (TNonce a') -∗ PUB⟨TNonce a, TNonce a'⟩))%I
  as "#pub_n".
{ iIntros "!> #link". rewrite public_TNonce. by iFrame "#". }
iAssert (□ (publicly_linked (TNonce a) (TNonce a') -∗ publicly_linked tg tg' -∗ PUB⟨tg, tg'⟩))%I
  as "#pub_tg".
{ iIntros "!> #link _". rewrite /tg /tg' public_tag public_TPair. iSplit; first done.
  iSplit; last done. by iApply "pub_n". }
have Htg : is_nonce tg = false by exact: Spec.is_nonce_tag.
have Htg' : is_nonce tg' = false by exact: Spec.is_nonce_tag.
iMod (public_lock_PublicLink_base (t:=tg) (t':=tg') [pl] (TNonce a) [pl'] (TNonce a') HE
        ltac:(rewrite Htg /=; tauto) ltac:(rewrite Htg' /=; tauto) with
  "ctx rec rec' pub_tg pub_n [] [] held held' pend pend' [] [] [rest_n] [rest_n'] st_n st_n'")
  as "(#link_tg & #link_n & _ & _)".
{ by rewrite /publicly_linked_in_l_deposit /tg [Spec.tag]unlock. }
{ by rewrite /publicly_linked_in_r_deposit /tg' [Spec.tag]unlock. }
{ done. }
{ done. }
{ iIntros "hold". rewrite /not_held_back_l /holds_back_l /=.
  rewrite (term_token_difference _ (↑termN.@"held".@tg) (↑termN.@"held")); last solve_ndisj.
  iFrame. }
{ iIntros "hold". rewrite /not_held_back_r /holds_back_r /=.
  rewrite (term_token_spec_difference _ (↑termN.@"held".@tg') (↑termN.@"held")); last solve_ndisj.
  iFrame. }
iDestruct ("pub_tg" with "link_n link_tg") as "#Hpub_tg".
iDestruct ("pub_n" with "link_n") as "#Hpub_n".
rewrite !Spec.aenc_key_pkey.
iMod (public_TSeal_release_AEnc_holds_back_key_l_fupd _ _ _ _ HE with "ctx Hpub_tg rel link_cl")
  as "hold".
iMod (public_TSeal_release_AEnc_holds_back_key_r_fupd _ _ _ _ HE with "ctx Hpub_tg rel' link_cr")
  as "hold'".
iModIntro. iExists (TNonce a), (TNonce a'). by iFrame "∗#".
Qed.

Lemma refines_nondet_aenc sk sk' N m m' (Ψ : val → val → iProp) :
  hypercryptis_ctx -∗
  minted sk -∗ minted_spec sk' -∗
  publicly_linked (Spec.pkey sk) (Spec.pkey sk') -∗
  linked (sk : term) (sk' : term) -∗
  minted m -∗ minted_spec m' -∗
  (∀ p p',
     ⌜nondet_open sk (Tag N) (TSeal (Spec.pkey sk) p) = Some m⌝ -∗
     ⌜nondet_open sk' (Tag N) (TSeal (Spec.pkey sk') p') = Some m'⌝ -∗
     term_token (TSeal (Spec.pkey sk) p) ⊤ -∗
     term_token_spec (TSeal (Spec.pkey sk') p') ⊤ -∗
     (∀ E, ⌜↑cryptisN ⊆ E⌝ -∗
        never_sealed_under_l (Spec.pkey sk) (↑seal_namespace p) -∗
        never_sealed_under_r (Spec.pkey sk') (↑seal_namespace p') -∗
        holds_back_key_l p (Spec.pkey sk) -∗ holds_back_key_r p' (Spec.pkey sk') ={E}=∗
        nondet_receipt_l sk N p p' m ∗
        nondet_receipt_r sk' N p p' m' ∗
        publicly_linked (TSeal (Spec.pkey sk) p) (TSeal (Spec.pkey sk') p') ∗
        PUB⟨TSeal (Spec.pkey sk) p, TSeal (Spec.pkey sk') p'⟩) ={⊤}=∗
     Ψ (TSeal (Spec.pkey sk) p) (TSeal (Spec.pkey sk') p')) -∗
  REL nondet_aenc (Spec.pkey sk) (Tag N) m << nondet_aenc (Spec.pkey sk') (Tag N) m' : Ψ.
Proof.
iIntros "#ctx #mint_sk #mint_sk' #link_pk #link_sk #mint_m #mint_m' post".
rel_apply_l (refines_nondet_aenc_l with "ctx mint_sk mint_m"). iIntros (p) "%Ho unsealed tt_c".
rel_apply_r (refines_nondet_aenc_r with "ctx mint_sk' mint_m'"). iIntros (p') "%Ho' unsealed' tts_c".
rel_values. iApply ("post" with "[//] [//] tt_c tts_c").
iIntros (E HE) "seal seal' hold hold'".
by iApply (nondet_seal sk sk' N p p' m m' HE with "ctx mint_sk mint_sk' link_pk link_sk mint_m mint_m'
             unsealed unsealed' seal seal' hold hold'").
Qed.

End Specs.

End NondetAenc.

Section Decryption.

Context `{!relocG Σ}.

Lemma refines_nondet_adec_l E K e k N c Ψ :
  (REL fill K (repr (nondet_open k N c) : expr) << e @ E : Ψ) -∗
  REL fill K (nondet_adec k N c) << e @ E : Ψ.
Proof. pure_twp_rel twp_nondet_adec. Qed.

Lemma refines_nondet_adec_r E K e k N c Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (repr (nondet_open k N c) : expr) @ E : Ψ) -∗
  REL e << fill K (nondet_adec k N c) @ E : Ψ.
Proof. pure_twp_rel twp_nondet_adec. Qed.

Definition rel_prim_l_nondet_adec (v1 v2 v3 : val) : RelPrimL Σ (nondet_adec v1 v2 v3) _ :=
  refines_nondet_adec_l.
Definition rel_prim_r_nondet_adec (v1 v2 v3 : val) : RelPrimR Σ (nondet_adec v1 v2 v3) _ :=
  refines_nondet_adec_r.

End Decryption.

#[global] Hint Resolve
  rel_prim_l_nondet_adec rel_prim_r_nondet_adec
  : rel_prims.
