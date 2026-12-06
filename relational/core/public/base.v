(** * The relation [PUB], its ghost state, and its invariant

[PUB⟨t, t'⟩] says that the attacker cannot tell [t] in the left run apart
from [t'] in the right run.

- [Tokens]: per-term tokens and metadata records.  For a ciphertext, the
  invariant keeps these on its key, so whoever holds the key's tokens
  controls how its ciphertexts are treated; for any other term, it keeps
  them on the term itself.
- [States]: the authoritative state maps for both runs, and the persistent
  fragments recording whether two terms are linked, publicly linked, or
  secret.
- [Relation]: two terms are related if they are built the same way from
  related parts, or if they are publicly linked and look alike to the
  attacker.
- [Subterms]: the immediate subterms of a term and chains of subterms.
- [Invariant]: for a hidden term, the invariant holds back the subterms on a
  chain down to a secret term, a nonce, or a linked term, together with a
  record of that chain; a term becomes public only when nothing holds it
  back.  For a public ciphertext whose payload is hidden, the invariant
  holds its key back the same way. *)

From elpi.apps Require Import locker.
From iris.algebra Require Import gmap gset.
From reloc Require Import reloc.
From cryptis Require Import cryptis.
From cryptis.hyper.core Require Import minted_spec term_meta_spec.
From cryptis.hyper.core.public Require Import state.
Import State.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation hypercryptisN := (cryptisN.@"hyper").
Abbreviation sealN := (hypercryptisN.@"seal").
Abbreviation termN := (hypercryptisN.@"term").
Abbreviation key_heldN := (hypercryptisN.@"key_held").

Class publicGpreS Σ := PublicGPreS {
  #[local] publicGpreS_states :: inG Σ (authUR (gmapUR term (authUR (optionUR stateR))));
  #[local] publicGpreS_term_meta :: term_metaGpreS Σ;
}.

Class publicGS Σ := PublicGS {
  #[global] public_states_inG :: inG Σ (authUR (gmapUR term (authUR (optionUR stateR))));
  #[global] public_term_meta_inG :: term_metaGS Σ;
  #[global] public_term_meta_spec_inG :: term_meta_specGS Σ;
  public_states_l : gname;
  public_states_r : gname;
}.

Definition publicΣ : gFunctors :=
  #[GFunctor (authUR (gmapUR term (authUR (optionUR stateR))));
    term_metaΣ].

#[global] Instance subG_publicGpreS Σ : subG publicΣ Σ → publicGpreS Σ.
Proof. solve_inG. Qed.

Section Public.

Context `{!relocG Σ, !publicGS Σ}.

Abbreviation iProp := (iProp Σ).
Abbreviation iPropO := (iPropO Σ).

Implicit Types t tsub tsup tbase t'sub t'sup t'base : term.
Implicit Types st : state.
Implicit Types states_l states_r : gmap term state.
Implicit Types P : term -> term -> iProp.

Section Tokens.

Definition seal_namespace (t : term) : namespace := sealN.@t.

Definition home_of_term t : term * namespace :=
  match t with
  | TSeal k t1 => (k, seal_namespace t1)
  | _ => (t, termN)
  end.

Definition public_token_l t : iProp := term_token (home_of_term t).1 (↑(home_of_term t).2).
Definition public_token_r t' : iProp := term_token_spec (home_of_term t').1 (↑(home_of_term t').2).

Definition states_token_l t : iProp :=
  term_token (home_of_term t).1 (↑(home_of_term t).2.@"states").
Definition states_token_r t' : iProp :=
  term_token_spec (home_of_term t').1 (↑(home_of_term t').2.@"states").

Definition states_meta_l t : iProp :=
  term_meta (home_of_term t).1 ((home_of_term t).2.@"states") ().
Definition states_meta_r t' : iProp :=
  term_meta_spec (home_of_term t').1 ((home_of_term t').2.@"states") ().

Definition holds_token_l t : iProp :=
  term_token (home_of_term t).1 (↑(home_of_term t).2.@"holds").
Definition holds_token_r t' : iProp :=
  term_token_spec (home_of_term t').1 (↑(home_of_term t').2.@"holds").

Definition holds_meta_l t (path : list term) tbase : iProp :=
  term_meta (home_of_term t).1 ((home_of_term t).2.@"holds") (path, tbase).
Definition holds_meta_r t' (path : list term) t'base : iProp :=
  term_meta_spec (home_of_term t').1 ((home_of_term t').2.@"holds") (path, t'base).

Definition not_held_back_l t : iProp :=
  term_token (home_of_term t).1 (↑(home_of_term t).2.@"held").
Definition not_held_back_r t' : iProp :=
  term_token_spec (home_of_term t').1 (↑(home_of_term t').2.@"held").

Definition holds_back_l t tsub : iProp :=
  term_token (home_of_term tsub).1 (↑(home_of_term tsub).2.@"held".@t).
Definition holds_back_r t' t'sub : iProp :=
  term_token_spec (home_of_term t'sub).1 (↑(home_of_term t'sub).2.@"held".@t').

Definition never_sealed_under_l k E : iProp := term_token k E.
Definition never_sealed_under_r k' E' : iProp := term_token_spec k' E'.

Definition key_not_held_back_l k : iProp := term_token k (↑key_heldN).
Definition key_not_held_back_r k' : iProp := term_token_spec k' (↑key_heldN).

Definition holds_back_key_l t k : iProp := term_token k (↑key_heldN.@t).
Definition holds_back_key_r t' k' : iProp := term_token_spec k' (↑key_heldN.@t').

Definition seal_release_l t : iProp :=
  term_token (home_of_term t).1 (↑(home_of_term t).2.@"release").
Definition seal_release_r t' : iProp :=
  term_token_spec (home_of_term t').1 (↑(home_of_term t').2.@"release").

#[global] Instance states_meta_l_persistent t : Persistent (states_meta_l t).
Proof. apply _. Qed.

#[global] Instance states_meta_r_persistent t' : Persistent (states_meta_r t').
Proof. apply _. Qed.

#[global] Instance holds_meta_l_persistent t path tbase :
  Persistent (holds_meta_l t path tbase).
Proof. apply _. Qed.

#[global] Instance holds_meta_r_persistent t' path t'base :
  Persistent (holds_meta_r t' path t'base).
Proof. apply _. Qed.

End Tokens.

Section States.

Definition states_auth_l states_l : iProp :=
  own public_states_l (● ((λ st, ● Some st ⋅ ◯ Some st) <$> states_l)).

Definition states_auth_r states_r : iProp :=
  own public_states_r (● ((λ st, ● Some st ⋅ ◯ Some st) <$> states_r)).

Definition pending_in_l t t' : iProp :=
  own public_states_l (◯ {[ t := ●{#1/2} Some (Pending t') ]}).

Definition pending_in_r t t' : iProp :=
  own public_states_r (◯ {[ t' := ●{#1/2} Some (Pending t) ]}).

Definition linked_in_l t t' : iProp :=
  own public_states_l (◯ {[ t := ◯ Some (Pending t') ]}).

Definition linked_in_r t t' : iProp :=
  own public_states_r (◯ {[ t' := ◯ Some (Pending t) ]}).

Definition linked t t' : iProp :=
  linked_in_l t t' ∧ linked_in_r t t'.

Definition publicly_linked_in_l t t' : iProp :=
  own public_states_l (◯ {[ t := ◯ Some (PublicLink t') ]}).

Definition publicly_linked_in_r t t' : iProp :=
  own public_states_r (◯ {[ t' := ◯ Some (PublicLink t) ]}).

Definition publicly_linked t t' : iProp :=
  publicly_linked_in_l t t' ∧ publicly_linked_in_r t t'.

Definition secret_in_l t : iProp :=
  own public_states_l (◯ {[ t := ◯ Some Secret ]}).

Definition secret_in_r t' : iProp :=
  own public_states_r (◯ {[ t' := ◯ Some Secret ]}).

#[global] Instance linked_in_l_persistent t t' : Persistent (linked_in_l t t').
Proof. apply _. Qed.

#[global] Instance linked_in_r_persistent t t' : Persistent (linked_in_r t t').
Proof. apply _. Qed.

#[global] Instance linked_persistent t t' : Persistent (linked t t').
Proof. apply _. Qed.

#[global] Instance publicly_linked_in_l_persistent t t' : Persistent (publicly_linked_in_l t t').
Proof. apply _. Qed.

#[global] Instance publicly_linked_in_r_persistent t t' : Persistent (publicly_linked_in_r t t').
Proof. apply _. Qed.

#[global] Instance publicly_linked_persistent t t' : Persistent (publicly_linked t t').
Proof. apply _. Qed.

#[global] Instance secret_in_l_persistent t : Persistent (secret_in_l t).
Proof. apply _. Qed.

#[global] Instance secret_in_r_persistent t' : Persistent (secret_in_r t').
Proof. apply _. Qed.

End States.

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

lock Definition public : term → term → iProp :=
  fix public t t' : iProp :=
    (minted t ∧ minted_spec t' ∧
     (same_shape public t t' ∨
      (publicly_linked t t' ∧
       (linked_shape public t t' ∨ (opaque_l t ∧ opaque_r t')))))%I.

#[local] Notation "PUB⟨ a , b ⟩" := (public a b)
  (at level 0, no associativity, format "PUB⟨ a , b ⟩").

Lemma public_eq t t' :
  PUB⟨t, t'⟩ ⊣⊢
  minted t ∧ minted_spec t' ∧
  (same_shape public t t' ∨
   (publicly_linked t t' ∧
    (linked_shape public t t' ∨ (opaque_l t ∧ opaque_r t')))).
Proof. rewrite unlock. by case: t. Qed.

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
Proof.
elim/term_ind': t t' => *; rewrite public_eq /same_shape /linked_shape /=;
  apply _.
Qed.

#[local] Lemma same_shape_timeless R t t' :
  (∀ tsub, tsize tsub < tsize t → ∀ t'sub, Timeless (R tsub t'sub)) →
  Timeless (same_shape R t t').
Proof.
rewrite /same_shape.
case: t => [n|t1 t2|a|kt t1|k t1|t1|pt wf nf] IH; try apply _.
- have ? t'sub : Timeless (R t1 t'sub).
    by apply: IH; rewrite (tsize_eq (TPair _ _)); lia.
  have ? t'sub : Timeless (R t2 t'sub).
    by apply: IH; rewrite (tsize_eq (TPair _ _)); lia.
  apply _.
- have ? t'sub : Timeless (R t1 t'sub).
    by apply: IH; rewrite (tsize_eq (TKey _ _)); lia.
  apply _.
- have ? t'sub : Timeless (R k t'sub).
    by apply: IH; rewrite (tsize_eq (TSeal _ _)); lia.
  have ? t'sub : Timeless (R t1 t'sub).
    by apply: IH; rewrite (tsize_eq (TSeal _ _)); lia.
  apply _.
- have ? t'sub : Timeless (R t1 t'sub).
    by apply: IH; rewrite (tsize_eq (THash _)); lia.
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
rewrite public_eq. by case: t {IH} => * /=; apply _.
Qed.

End Relation.

Section Subterms.

Inductive is_immediate_subterm : term → term → Prop :=
  | SubtermPairL t1 t2 : is_immediate_subterm t1 (TPair t1 t2)
  | SubtermPairR t1 t2 : is_immediate_subterm t2 (TPair t1 t2)
  | SubtermKey kt t1 : is_immediate_subterm t1 (TKey kt t1)
  | SubtermSealKey k t1 : is_immediate_subterm k (TSeal k t1)
  | SubtermSealBody k t1 : is_immediate_subterm t1 (TSeal k t1)
  | SubtermHash t1 : is_immediate_subterm t1 (THash t1).

Inductive subterm_path : term → list term → term → Prop :=
  | SubtermPathOne tsub t :
      is_immediate_subterm tsub t →
      subterm_path t [] tsub
  | SubtermPathStep tsub path tbase t :
      is_immediate_subterm tsub t →
      subterm_path tsub path tbase →
      subterm_path t (tsub :: path) tbase.

End Subterms.

Section Invariant.

#[local] Notation "PUB⟨ a , b ⟩" := (public a b)
  (at level 0, no associativity, format "PUB⟨ a , b ⟩").

Definition states_auth states_l states_r : iProp :=
  states_auth_l states_l ∗ states_auth_r states_r.

Definition holds_back_chain_l t path tbase : iProp :=
  ⌜subterm_path t path tbase⌝ ∗
  ([∗ list] t1 ∈ path, holds_back_l t t1) ∗
  (secret_in_l tbase ∨ (⌜is_nonce tbase⌝ ∨ ∃ t'base, linked_in_l tbase t'base) ∗ holds_back_l t tbase).

Definition holds_back_chain_r t' path t'base : iProp :=
  ⌜subterm_path t' path t'base⌝ ∗
  ([∗ list] t1' ∈ path, holds_back_r t' t1') ∗
  (secret_in_r t'base ∨ (⌜is_nonce t'base⌝ ∨ ∃ tbase, linked_in_r tbase t'base) ∗ holds_back_r t' t'base).

Definition not_publicly_linked_in_l_deposit t : iProp :=
  ⌜is_nonce t⌝ ∨
  ∃ path tbase, holds_back_chain_l t path tbase ∗ holds_meta_l t path tbase.

Definition not_publicly_linked_in_r_deposit t' : iProp :=
  ⌜is_nonce t'⌝ ∨
  ∃ path t'base, holds_back_chain_r t' path t'base ∗ holds_meta_r t' path t'base.

Definition publicly_linked_in_l_deposit t t' : iProp :=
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

Definition publicly_linked_in_r_deposit t t' : iProp :=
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

Definition states_l_deposit states_l : iProp :=
  [∗ map] t ↦ st ∈ states_l,
    states_meta_l t ∗
    match st with
    | Pending t' => pending_in_l t t' ∗ not_publicly_linked_in_l_deposit t
    | PublicLink t' => not_held_back_l t ∗ publicly_linked_in_l_deposit t t'
    | Secret => not_publicly_linked_in_l_deposit t
    | Invalid => False
    end.

Definition states_r_deposit states_r : iProp :=
  [∗ map] t' ↦ st ∈ states_r,
    states_meta_r t' ∗
    match st with
    | Pending t => pending_in_r t t' ∗ not_publicly_linked_in_r_deposit t'
    | PublicLink t => not_held_back_r t' ∗ publicly_linked_in_r_deposit t t'
    | Secret => not_publicly_linked_in_r_deposit t'
    | Invalid => False
    end.

Definition states_deposit states_l states_r : iProp :=
  states_l_deposit states_l ∗ states_r_deposit states_r.

Definition states_l_publicly_linked_consistent states_l : iProp :=
  ∀ t t', ⌜states_l !! t = Some (PublicLink t')⌝ → PUB⟨t, t'⟩.

Definition states_r_publicly_linked_consistent states_r : iProp :=
  ∀ t t', ⌜states_r !! t' = Some (PublicLink t)⌝ → PUB⟨t, t'⟩.

Definition states_publicly_linked_consistent states_l states_r : iProp :=
  states_l_publicly_linked_consistent states_l ∗
  states_r_publicly_linked_consistent states_r.

Definition public_inv states_l states_r : iProp :=
  states_auth states_l states_r ∗
  states_deposit states_l states_r ∗
  states_publicly_linked_consistent states_l states_r.

Definition public_ctx : iProp :=
  inv cryptisN (∃ states_l states_r, public_inv states_l states_r).

Definition hypercryptis_ctx : iProp :=
  term_meta_ctx ∗ term_meta_spec_ctx ∗ public_ctx.

#[global] Instance not_publicly_linked_in_l_deposit_timeless t :
  Timeless (not_publicly_linked_in_l_deposit t).
Proof. rewrite /not_publicly_linked_in_l_deposit /holds_back_chain_l /holds_back_l. apply _. Qed.

#[global] Instance not_publicly_linked_in_r_deposit_timeless t' :
  Timeless (not_publicly_linked_in_r_deposit t').
Proof. rewrite /not_publicly_linked_in_r_deposit /holds_back_chain_r /holds_back_r. apply _. Qed.

#[global] Instance states_l_deposit_timeless states_l :
  Timeless (states_l_deposit states_l).
Proof.
apply big_sepM_timeless => t st.
rewrite /publicly_linked_in_l_deposit /holds_back_key_l /key_not_held_back_l /seal_release_l
  /not_held_back_l /pending_in_l.
repeat case_match; apply _.
Qed.

#[global] Instance states_r_deposit_timeless states_r :
  Timeless (states_r_deposit states_r).
Proof.
apply big_sepM_timeless => t' st.
rewrite /publicly_linked_in_r_deposit /holds_back_key_r /key_not_held_back_r /seal_release_r
  /not_held_back_r /pending_in_r.
repeat case_match; apply _.
Qed.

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
rewrite /public_inv /states_auth
        /states_auth_l /states_auth_r
        /states_deposit
        /states_l_deposit /states_r_deposit
        !fmap_empty !big_sepM_empty.
iFrame. rewrite !left_id.
iSplit.
- iIntros (t t') "%Hcontra". by rewrite lookup_empty in Hcontra.
- iIntros (t t') "%Hcontra". by rewrite lookup_empty in Hcontra.
Qed.
