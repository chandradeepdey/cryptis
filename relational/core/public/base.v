(** * The relation [PUB] and its invariant

[PUB⟨t, t'⟩] says that the attacker cannot tell [t] in the left run apart
from [t'] in the right run.

- [Subterms]: the immediate parts of a term and chains of parts.
- [Relation]: two terms are related if they are built the same way from
  related parts, or if they are publicly linked and look alike to the
  attacker.
- [Invariant]: for a hidden term, the invariant holds back the parts on a
  chain down to a secret term, a nonce, or a linked term, and records that
  chain when the term enters the states map; a term becomes public only
  when nothing holds it back.  For a public ciphertext whose payload is
  hidden, the invariant holds its key back the same way. *)

From iris.algebra Require Import gmap gset.
From reloc Require Import reloc.
From cryptis Require Import cryptis.
From cryptis.hyper.core Require Import minted_spec term_meta_spec.
From cryptis.hyper.core.public Require Import state states.
Import State.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Public.

Context `{!relocG Σ, !publicGS Σ}.

Abbreviation iProp := (iProp Σ).
Abbreviation iPropO := (iPropO Σ).

Implicit Types t tsub tsup tbase t'sub t'sup t'base : term.
Implicit Types st : state.
Implicit Types states_l states_r : gmap term state.
Implicit Types P : term -> term -> iProp.

Section Subterms.

Inductive is_immediate_subterm : term → term → Prop :=
  | SubtermPairL t1 t2 : is_immediate_subterm t1 (TPair t1 t2)
  | SubtermPairR t1 t2 : is_immediate_subterm t2 (TPair t1 t2)
  | SubtermKey kt t1 : is_immediate_subterm t1 (TKey kt t1)
  | SubtermSealKey k t1 : is_immediate_subterm k (TSeal k t1)
  | SubtermSealBody k t1 : is_immediate_subterm t1 (TSeal k t1)
  | SubtermHash t1 : is_immediate_subterm t1 (THash t1).

Lemma is_immediate_subterm_aenc_key (sk : aenc_key) :
  is_immediate_subterm (seed_of_aenc_key sk) sk.
Proof. rewrite [term_of_aenc_key]unlock. exact: SubtermKey. Qed.

Lemma is_immediate_subterm_sign_key (sk : sign_key) :
  is_immediate_subterm (seed_of_sign_key sk) sk.
Proof. rewrite [term_of_sign_key]unlock. exact: SubtermKey. Qed.

Lemma is_immediate_subterm_lt tsub t :
  is_immediate_subterm tsub t → tsize tsub < tsize t.
Proof.
case => *;
  [ rewrite (tsize_eq (TPair _ _))
  | rewrite (tsize_eq (TPair _ _))
  | rewrite (tsize_eq (TKey _ _))
  | rewrite (tsize_eq (TSeal _ _))
  | rewrite (tsize_eq (TSeal _ _))
  | rewrite (tsize_eq (THash _)) ]; lia.
Qed.

Inductive subterm_path : term → list term → term → Prop :=
  | SubtermPathOne tsub t :
      is_immediate_subterm tsub t →
      subterm_path t [] tsub
  | SubtermPathStep tsub path tbase t :
      is_immediate_subterm tsub t →
      subterm_path tsub path tbase →
      subterm_path t (tsub :: path) tbase.

Lemma subterm_path_lt t path tbase :
  subterm_path t path tbase → tsize tbase < tsize t.
Proof.
elim => [?? /is_immediate_subterm_lt // | ???? /is_immediate_subterm_lt ? _ ?]; lia.
Qed.

End Subterms.

Section Relation.

Definition same_shape (R : term → term → iProp) t t' : iProp :=
  match t, t' with
  | TInt n, TInt n' => ⌜n = n'⌝
  | TPair t1 t2, TPair t1' t2' => R t1 t1' ∧ R t2 t2'
  | TKey kt t1, TKey kt' t1' => ⌜kt = kt'⌝ ∧ R t1 t1'
  | TSeal k t1, TSeal k' t1' => R k k' ∧ R t1 t1'
  | THash t1, THash t1' => R t1 t1'
  | _, _ => False
  end.

Definition linked_shape (R : term → term → iProp) t t' : iProp :=
  match t, t' with
  | TKey kt t1, TKey kt' t1' =>
    ⌜kt = kt'⌝ ∧ linked t1 t1' ∧
    (* [R (TKey AEnc t1) (TKey AEnc t1')] and [R (TKey Verify t1) (TKey Verify t1')],
       reduced to only the extra bits for the termination checker *)
    match kt with
    | ADec => publicly_linked (TKey AEnc t1) (TKey AEnc t1')
    | Sign => publicly_linked (TKey Verify t1) (TKey Verify t1')
    | _ => True
    end
  | TSeal k t1, TSeal k' t1' =>
    linked k k' ∧
    □ match k, k' with
      | TKey kt k1, TKey kt' k1' =>
        match kt, kt' with
        | Sign, Sign =>
          (* [R (TKey Verify k1) (TKey Verify k1')], inlined for the
             termination checker. *)
          (R k1 k1' ∨
           (publicly_linked (TKey Verify k1) (TKey Verify k1') ∧ linked k1 k1')) ∧
          R t1 t1'
        | AEnc, AEnc => R t1 t1' ∨ linked t1 t1'
        | SEnc, SEnc => True
        | _, _ => False
        end
      | _, _ => False
      end
  | THash t1, THash t1' => linked t1 t1'
  | _, _ => False
  end.

Definition opaque_l t : iProp :=
  match t with
  | TNonce _ => True
  | THash t1 => secret_in_l t1
  | TSeal k t1 =>
    match k with
    | TKey AEnc s => secret_in_l (TKey ADec s) ∧ secret_in_l t1
    | TKey SEnc _ => secret_in_l k
    | _ => False
    end
  | _ => False
  end.

Definition opaque_r t' : iProp :=
  match t' with
  | TNonce _ => True
  | THash t1' => secret_in_r t1'
  | TSeal k' t1' =>
    match k' with
    | TKey AEnc s' => secret_in_r (TKey ADec s') ∧ secret_in_r t1'
    | TKey SEnc _ => secret_in_r k'
    | _ => False
    end
  | _ => False
  end.

Fixpoint public t t' : iProp :=
  minted t ∧ minted_spec t' ∧
  (same_shape public t t' ∨
   (publicly_linked t t' ∧
    (linked_shape public t t' ∨ (opaque_l t ∧ opaque_r t')))).

#[local] Notation "PUB⟨ a , b ⟩" := (public a b)
  (at level 0, no associativity, format "PUB⟨ a , b ⟩").

#[global] Instance same_shape_persistent R t t' :
  (∀ a b, Persistent (R a b)) → Persistent (same_shape R t t').
Proof. move=> ?. rewrite /same_shape. case: t; case: t' => *; apply _. Qed.

#[global] Instance linked_shape_persistent R t t' : Persistent (linked_shape R t t').
Proof. rewrite /linked_shape. case: t; case: t' => *; apply _. Qed.

#[global] Instance opaque_l_persistent t : Persistent (opaque_l t).
Proof. rewrite /opaque_l. apply _. Qed.

#[global] Instance opaque_r_persistent t' : Persistent (opaque_r t').
Proof. rewrite /opaque_r. apply _. Qed.

#[global] Instance public_persistent t t' : Persistent (PUB⟨t, t'⟩).
Proof. elim/term_ind': t t' => /=; rewrite /same_shape /linked_shape; apply _. Qed.

#[local] Lemma same_shape_timeless R t t' :
  (∀ tsub, tsize tsub < tsize t → ∀ t'sub, Timeless (R tsub t'sub)) →
  Timeless (same_shape R t t').
Proof.
move=> IH.
have {}IH tsub t'sub : is_immediate_subterm tsub t → Timeless (R tsub t'sub).
  by move=> /is_immediate_subterm_lt ?; exact: IH.
rewrite /same_shape.
case: t IH => [n|t1 t2|a|kt t1|k t1|t1|pt wf nf] IH; try apply _.
- have ? := IH t1 _ (SubtermPairL _ _).
  have ? := IH t2 _ (SubtermPairR _ _).
  apply _.
- have ? := IH t1 _ (SubtermKey _ _).
  apply _.
- have ? := IH k _ (SubtermSealKey _ _).
  have ? := IH t1 _ (SubtermSealBody _ _).
  apply _.
- have ? := IH t1 _ (SubtermHash _).
  apply _.
Qed.

#[local] Lemma linked_shape_timeless R t t' :
  (∀ tsub, tsize tsub < tsize t → ∀ t'sub, Timeless (R tsub t'sub)) →
  Timeless (linked_shape R t t').
Proof.
rewrite /linked_shape.
case: t => [n|t1 t2|a|kt t1|k t1|t1|pt wf nf] IH; try apply _.
have ? t'sub : Timeless (R t1 t'sub).
  by apply: IH; rewrite (tsize_eq (TSeal _ _)); lia.
case: k IH => [n|k1 k2|a|kt k1|k k1|k1|pt wf nf] IH; try apply _.
have ? t'sub : Timeless (R k1 t'sub).
  by apply: IH; rewrite (tsize_eq (TSeal _ _)) (tsize_eq (TKey _ _)); lia.
apply _.
Qed.

#[global] Instance opaque_l_timeless t : Timeless (opaque_l t).
Proof. rewrite /opaque_l. apply _. Qed.

#[global] Instance opaque_r_timeless t' : Timeless (opaque_r t').
Proof. rewrite /opaque_r. apply _. Qed.

#[global] Instance public_timeless t t' : Timeless (PUB⟨t, t'⟩).
Proof.
elim/term_lt_ind: t t' => t IH t'.
have := same_shape_timeless t' IH.
have := linked_shape_timeless t' IH.
by case: t {IH} => * /=; apply _.
Qed.

End Relation.

Section Invariant.

#[local] Notation "PUB⟨ a , b ⟩" := (public a b)
  (at level 0, no associativity, format "PUB⟨ a , b ⟩").

Definition holds_back_chain_l t path tbase : iProp :=
  ⌜subterm_path t path tbase⌝ ∗
  ([∗ list] t1 ∈ path, holds_back_l t t1) ∗
  (secret_in_l tbase ∨ (⌜is_nonce tbase⌝ ∨ ∃ t'base, linked_in_l tbase t'base) ∗ holds_back_l t tbase).

Definition holds_back_chain_r t' path t'base : iProp :=
  ⌜subterm_path t' path t'base⌝ ∗
  ([∗ list] t1' ∈ path, holds_back_r t' t1') ∗
  (secret_in_r t'base ∨ (⌜is_nonce t'base⌝ ∨ ∃ tbase, linked_in_r tbase t'base) ∗ holds_back_r t' t'base).

Definition hidden_by_chain_l t : iProp :=
  ⌜is_nonce t⌝ ∨ ∃ path tbase, holds_back_chain_l t path tbase.

Definition hidden_by_chain_r t' : iProp :=
  ⌜is_nonce t'⌝ ∨ ∃ path t'base, holds_back_chain_r t' path t'base.

Definition not_publicly_linked_deposit_l t : iProp :=
  ⌜is_nonce t⌝ ∨
  ∃ path tbase, holds_back_chain_l t path tbase ∗ states_meta_via_l t path tbase.

Definition not_publicly_linked_deposit_r t' : iProp :=
  ⌜is_nonce t'⌝ ∨
  ∃ path t'base, holds_back_chain_r t' path t'base ∗ states_meta_via_r t' path t'base.

Definition publicly_linked_deposit_l t t' : iProp :=
  match t, t' with
  | TSeal k t1, TSeal k' t1' =>
    match k with
    | TKey AEnc s =>
      (PUB⟨t1, t1'⟩ ∨ secret_in_l (TKey ADec s)) ∗ seal_release_l (TSeal k t1) ∨
      (∃ dk', linked_in_l (TKey ADec s) dk') ∗ holds_back_key_l t1 k
    | TKey SEnc s =>
      (PUB⟨t1, t1'⟩ ∨ secret_in_l (TKey SEnc s)) ∗ seal_release_l (TSeal k t1) ∨
      (∃ dk', linked_in_l (TKey SEnc s) dk') ∗ holds_back_key_l t1 k
    | _ => PUB⟨t1, t1'⟩
    end
  | TKey ADec s, _ => key_not_held_back_l (TKey AEnc s)
  | TKey SEnc s, _ => key_not_held_back_l (TKey SEnc s)
  | _, _ => True
  end.

Definition publicly_linked_deposit_r t t' : iProp :=
  match t', t with
  | TSeal k' t1', TSeal k t1 =>
    match k' with
    | TKey AEnc s' =>
      (PUB⟨t1, t1'⟩ ∨ secret_in_r (TKey ADec s')) ∗ seal_release_r (TSeal k' t1') ∨
      (∃ dk, linked_in_r dk (TKey ADec s')) ∗ holds_back_key_r t1' k'
    | TKey SEnc s' =>
      (PUB⟨t1, t1'⟩ ∨ secret_in_r (TKey SEnc s')) ∗ seal_release_r (TSeal k' t1') ∨
      (∃ dk, linked_in_r dk (TKey SEnc s')) ∗ holds_back_key_r t1' k'
    | _ => PUB⟨t1, t1'⟩
    end
  | TKey ADec s', _ => key_not_held_back_r (TKey AEnc s')
  | TKey SEnc s', _ => key_not_held_back_r (TKey SEnc s')
  | _, _ => True
  end.

Definition states_l_deposits states_l : iProp :=
  [∗ map] t ↦ st ∈ states_l,
    match st with
    | PublicLink t' => publicly_linked_deposit_l t t' ∗ not_held_back_l t
    | _ => not_publicly_linked_deposit_l t
    end.

Definition states_r_deposits states_r : iProp :=
  [∗ map] t' ↦ st ∈ states_r,
    match st with
    | PublicLink t => publicly_linked_deposit_r t t' ∗ not_held_back_r t'
    | _ => not_publicly_linked_deposit_r t'
    end.

Definition states_deposits states_l states_r : iProp :=
  states_l_deposits states_l ∗ states_r_deposits states_r.

Definition public_PublicLink_l_consistent states_l : iProp :=
  ∀ t t', ⌜states_l !! t = Some (PublicLink t')⌝ → public t t'.

Definition public_PublicLink_r_consistent states_r : iProp :=
  ∀ t t', ⌜states_r !! t' = Some (PublicLink t)⌝ → public t t'.

Definition public_PublicLink_consistent states_l states_r : iProp :=
  public_PublicLink_l_consistent states_l ∗ public_PublicLink_r_consistent states_r.

Definition public_inv states_l states_r : iProp :=
  states_inv states_l states_r ∗
  states_deposits states_l states_r ∗
  public_PublicLink_consistent states_l states_r.

Definition public_ctx : iProp :=
  inv cryptisN (∃ states_l states_r, public_inv states_l states_r).

#[global] Instance hidden_by_chain_l_timeless t : Timeless (hidden_by_chain_l t).
Proof. rewrite /hidden_by_chain_l /holds_back_chain_l /holds_back_l. apply _. Qed.

#[global] Instance hidden_by_chain_r_timeless t' : Timeless (hidden_by_chain_r t').
Proof. rewrite /hidden_by_chain_r /holds_back_chain_r /holds_back_r. apply _. Qed.

#[global] Instance not_publicly_linked_deposit_l_timeless t :
  Timeless (not_publicly_linked_deposit_l t).
Proof. rewrite /not_publicly_linked_deposit_l /holds_back_chain_l /holds_back_l. apply _. Qed.

#[global] Instance not_publicly_linked_deposit_r_timeless t' :
  Timeless (not_publicly_linked_deposit_r t').
Proof. rewrite /not_publicly_linked_deposit_r /holds_back_chain_r /holds_back_r. apply _. Qed.

Lemma not_publicly_linked_deposit_l_hidden_by_chain_l t :
  not_publicly_linked_deposit_l t -∗ hidden_by_chain_l t.
Proof. iIntros "[?|(%path & %tbase & ? & _)]"; [by iLeft | iRight; by iExists _, _]. Qed.

Lemma not_publicly_linked_deposit_r_hidden_by_chain_r t' :
  not_publicly_linked_deposit_r t' -∗ hidden_by_chain_r t'.
Proof. iIntros "[?|(%path & %t'base & ? & _)]"; [by iLeft | iRight; by iExists _, _]. Qed.

Lemma not_publicly_linked_deposit_l_holds_back_chain_l t path tbase :
  ¬ is_nonce t →
  states_meta_via_l t path tbase -∗ not_publicly_linked_deposit_l t -∗
  holds_back_chain_l t path tbase.
Proof.
iIntros (Ht) "#via [%Hn|(%path1 & %tbase1 & chain & via1)]"; first by case: (Ht Hn).
by iDestruct (states_meta_via_l_agree with "via via1") as %[-> ->].
Qed.

Lemma not_publicly_linked_deposit_r_holds_back_chain_r t' path t'base :
  ¬ is_nonce t' →
  states_meta_via_r t' path t'base -∗ not_publicly_linked_deposit_r t' -∗
  holds_back_chain_r t' path t'base.
Proof.
iIntros (Ht) "#via [%Hn|(%path1 & %t'base1 & chain & via1)]"; first by case: (Ht Hn).
by iDestruct (states_meta_via_r_agree with "via via1") as %[-> ->].
Qed.

#[global] Instance states_l_deposits_timeless states_l :
  Timeless (states_l_deposits states_l).
Proof.
apply big_sepM_timeless => t st.
rewrite /publicly_linked_deposit_l /holds_back_key_l /key_not_held_back_l /seal_release_l
  /not_held_back_l.
repeat case_match; apply _.
Qed.

#[global] Instance states_r_deposits_timeless states_r :
  Timeless (states_r_deposits states_r).
Proof.
apply big_sepM_timeless => t' st.
rewrite /publicly_linked_deposit_r /holds_back_key_r /key_not_held_back_r /seal_release_r
  /not_held_back_r.
repeat case_match; apply _.
Qed.

Definition hypercryptis_ctx : iProp :=
  term_meta_ctx ∗ term_meta_spec_ctx ∗ public_ctx.

#[global] Instance hypercryptis_ctx_has_term_meta_ctx : HasTermMetaCtx hypercryptis_ctx.
Proof. split; last apply _. by iIntros "#[H _]". Qed.

#[global] Instance hypercryptis_ctx_has_term_meta_spec_ctx : HasTermMetaSpecCtx hypercryptis_ctx.
Proof. split; last apply _. by iIntros "#[_ [H _]]". Qed.

End Invariant.

End Public.

Notation "PUB⟨ a , b ⟩" := (public a b)
  (at level 0, no associativity, format "PUB⟨ a , b ⟩").


Lemma publicGS_alloc `{!relocG Σ} E :
  publicGpreS Σ →
  ⊢ |={E}=> ∃ (H : publicGS Σ),
              hypercryptis_ctx.
Proof.
move=> [? ?]; iStartProof.
iMod term_metaGS_alloc as "[% #?]".
iMod term_meta_specGS_alloc as "[% #?]".
iMod (own_alloc (● (∅ : gmapUR term (authUR (optionUR stateR)))))
  as "[%public_states_l Hstates_l]"; first by apply auth_auth_valid.
iMod (own_alloc (● (∅ : gmapUR term (authUR (optionUR stateR)))))
  as "[%public_states_r Hstates_r]"; first by apply auth_auth_valid.
pose (Hpub := PublicGS _ _ _ public_states_l public_states_r).
iExists Hpub.
iMod (inv_alloc cryptisN _
        (∃ states_l states_r, public_inv states_l states_r)%I
        with "[Hstates_l Hstates_r]") as "#Hinv"; last by iFrame "#∗".
iModIntro. iExists ∅, ∅.
rewrite /public_inv /states_inv
        /states_auth_l /states_auth_r
        /states_deposits
        /states_l_deposits /states_r_deposits
        !fmap_empty !dom_empty_L !big_sepM_empty !big_sepS_empty.
iFrame. rewrite !left_id.
iSplit.
- iIntros (t t') "%Hcontra". by rewrite lookup_empty in Hcontra.
- iIntros (t t') "%Hcontra". by rewrite lookup_empty in Hcontra.
Qed.
