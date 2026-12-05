(** * IND-CCA2 for nondeterministic asymmetric encryption

The attacker has a decryption oracle for every ciphertext but the
challenge.  Alice keeps the challenge in a lock-protected cell that is
written once, and the oracle reads it.

- [Cell]: the lock resource for the cell.  Before the challenge it holds the
  never-sealed tokens of Alice's key, so no ciphertext under the key is
  honest.  Afterwards it holds the tokens of every other payload, so the
  challenge is the only honest one.
- [Game]: the oracle, Alice, and the game. *)

From cryptis Require Import cryptis primitives.
From reloc Require Import reloc.
From cryptis.hyper Require Import lib.
From cryptis.hyper.core Require Import minted_spec term_meta_spec public.
From cryptis.hyper.primitives Require Import with_cryptis attacker.
From cryptis.hyper Require Import adequacy proofmode.
From cryptis.hyper.examples Require Import nondet_aenc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation ind_cca2N := (nroot.@"ind_cca2").
Abbreviation storeN := (ind_cca2N.@"store").

Section CCA2.

Context `{!relocG Σ, !publicGS Σ}.
Abbreviation iProp := (iProp Σ).

Implicit Types (t u : term).
Implicit Types (skA : aenc_key).

Variable N : namespace.

(**
[[
A --> *: pkA
* --> A: msg_0
* --> A: msg_1
A --> *: {nonce, msg_b}@pkA
* --> A: guess
]]

The oracle answers every query [t] with the payload of [t] under [skA],
except for the challenge ciphertext. *)

Definition oracle : val := rec: "loop" "sys" "c" "sk" "lk" "chal" :=
  let: "t" := recv "c" in
  acquire "sys" "lk";;
  let: "res" :=
    match: open "sk" "t" with
      SOME "u" =>
        if: (match: !"chal" with SOME "ct" => eq_term "ct" "t" | NONE => #false end)
        then TInt 0 else "u"
    | NONE => TInt 0
    end
  in
  release "lk";;
  send "c" "res";;
  "loop" "sys" "c" "sk" "lk" "chal".

Definition setup : val := λ: "sys",
  let: "chan_alice" := new_channel "sys" in
  let: "chan_oracle" := new_channel "sys" in
  let: "skA" := mk_aenc_key #() in
  let: "pkA" := pkey "skA" in
  let: "chal" := ref NONE in
  let: "lk" := newlock #() in
  spawn "sys" (λ: <>, oracle "sys" "chan_oracle" "skA" "lk" "chal");;
  send "chan_alice" "pkA";;
  ("chan_alice", "skA", "lk", "chal").

Definition alice (b : bool) : val := λ: "sys",
  let: "s" := setup "sys" in
  let: "c" := Fst (Fst (Fst "s")) in
  let: "skA" := Snd (Fst (Fst "s")) in
  let: "lk" := Snd (Fst "s") in
  let: "chal" := Snd "s" in
  let: "pkA" := pkey "skA" in
  let: "msg_0" := recv "c" in
  let: "msg_1" := recv "c" in
  let: "msg" := if: #b then "msg_0" else "msg_1" in
  let: "ct" := nondet_aenc "pkA" (Tag $ N.@"m") "msg" in
  acquire "sys" "lk";;
  "chal" <- SOME "ct";;
  release "lk";;
  send "c" "ct";;
  let: "guess" := recv "c" in
  eq_term (TInt 1) "guess".

Section Cell.

Definition cell_inv skA skA' (l l' : loc) : iProp :=
  (l ↦ NONEV ∗ l' ↦ₛ NONEV ∗
   term_token (Spec.pkey skA) (↑sealN) ∗
   term_token_spec (Spec.pkey skA') (↑sealN)) ∨
  (∃ pl pl',
    l ↦ SOMEV (TSeal (Spec.pkey skA) pl) ∗
    l' ↦ₛ SOMEV (TSeal (Spec.pkey skA') pl') ∗
    term_token (Spec.pkey skA)
      (↑sealN ∖ ↑seal_namespace pl) ∗
    term_token_spec (Spec.pkey skA')
      (↑sealN ∖ ↑seal_namespace pl') ∗
    publicly_linked (TSeal (Spec.pkey skA) pl)
      (TSeal (Spec.pkey skA') pl') ∗
    term_meta (seed_of_aenc_key skA) storeN () ∗
    PUB⟨TSeal (Spec.pkey skA) pl,
        TSeal (Spec.pkey skA') pl'⟩).

Lemma cell_unsealed_l E skA t t' u :
  ↑cryptisN ⊆ E →
  Spec.open skA t = Some u →
  hypercryptis_ctx -∗
  term_token (Spec.pkey skA) (↑sealN) -∗
  publicly_linked t t' ={E}=∗ False.
Proof.
move=> HE /Spec.open_aenc_key_Some ->. rewrite Spec.aenc_key_pkey.
iIntros "#ctx tok #[Hl _]".
iApply (linked_in_l_states_token_fupd _ _ HE with "ctx [Hl] [tok]").
- by iApply publicly_linked_in_l_linked_in_l.
- rewrite /states_token_l /=. iApply (term_token_drop with "tok"). rewrite /seal_namespace. solve_ndisj.
Qed.

Lemma cell_unsealed_r E skA' t t' u' :
  ↑cryptisN ⊆ E →
  Spec.open skA' t' = Some u' →
  hypercryptis_ctx -∗
  term_token_spec (Spec.pkey skA') (↑sealN) -∗
  publicly_linked t t' ={E}=∗ False.
Proof.
move=> HE /Spec.open_aenc_key_Some ->. rewrite Spec.aenc_key_pkey.
iIntros "#ctx tok #[_ Hl]".
iApply (linked_in_r_states_token_fupd _ _ HE with "ctx [Hl] [tok]").
- by iApply publicly_linked_in_r_linked_in_r.
- rewrite /states_token_r /=. iApply (term_token_spec_drop with "tok"). rewrite /seal_namespace. solve_ndisj.
Qed.

Lemma seal_namespace_disj pl u :
  u ≠ pl →
  (↑seal_namespace u.@"states" : coPset) ⊆
  ↑sealN ∖ ↑seal_namespace pl.
Proof.
move=> ne. apply subseteq_difference_r; last by rewrite /seal_namespace; solve_ndisj.
have Hd : (↑seal_namespace u : coPset) ## ↑seal_namespace pl.
{ rewrite /seal_namespace. by apply ndot_ne_disjoint. }
have : ↑seal_namespace u.@"states" ⊆ (↑seal_namespace u : coPset)
  by solve_ndisj.
set_solver.
Qed.

Lemma cell_challenge_l E skA pl t t' u :
  ↑cryptisN ⊆ E →
  Spec.open skA t = Some u →
  hypercryptis_ctx -∗
  term_token (Spec.pkey skA)
    (↑sealN ∖ ↑seal_namespace pl) -∗
  publicly_linked t t' ={E}=∗
  ⌜u = pl⌝ ∗
  term_token (Spec.pkey skA)
    (↑sealN ∖ ↑seal_namespace pl).
Proof.
move=> HE Ho. case: (decide (u = pl)) => [-> | ne].
{ by iIntros "_ $ _". }
have Hsub := seal_namespace_disj ne.
move/Spec.open_aenc_key_Some: Ho => ->. rewrite Spec.aenc_key_pkey in Hsub *.
iIntros "#ctx tok #[Hl _]".
iMod (linked_in_l_states_token_fupd _ _ HE with "ctx [Hl] [tok]") as "[]".
- by iApply publicly_linked_in_l_linked_in_l.
- rewrite /states_token_l /=. by iApply (term_token_drop with "tok").
Qed.

Lemma cell_challenge_r E skA' pl' t t' u' :
  ↑cryptisN ⊆ E →
  Spec.open skA' t' = Some u' →
  hypercryptis_ctx -∗
  term_token_spec (Spec.pkey skA')
    (↑sealN ∖ ↑seal_namespace pl') -∗
  publicly_linked t t' ={E}=∗
  ⌜u' = pl'⌝ ∗
  term_token_spec (Spec.pkey skA')
    (↑sealN ∖ ↑seal_namespace pl').
Proof.
move=> HE Ho. case: (decide (u' = pl')) => [-> | ne].
{ by iIntros "_ $ _". }
have Hsub := seal_namespace_disj ne.
move/Spec.open_aenc_key_Some: Ho => ->. rewrite Spec.aenc_key_pkey in Hsub *.
iIntros "#ctx tok #[_ Hl]".
iMod (linked_in_r_states_token_fupd _ _ HE with "ctx [Hl] [tok]") as "[]".
- by iApply publicly_linked_in_r_linked_in_r.
- rewrite /states_token_r /=. by iApply (term_token_spec_drop with "tok").
Qed.

End Cell.

Section Game.

Lemma oracle_open_refinement skA skA' (l l' : loc) t t' :
  hypercryptis_ctx -∗
  cell_inv skA skA' l l' -∗
  PUB⟨Spec.pkey skA, Spec.pkey skA'⟩ -∗
  publicly_linked (Spec.pkey skA) (Spec.pkey skA') -∗
  PUB⟨t, t'⟩ ={⊤}=∗
  cell_inv skA skA' l l' ∗
  (⌜Spec.open skA t = None ∧ Spec.open skA' t' = None⌝ ∨
   ∃ u u', ⌜Spec.open skA t = Some u ∧ Spec.open skA' t' = Some u'⌝ ∗
     (PUB⟨u, u'⟩ ∨ publicly_linked t t')).
Proof.
iIntros "#Hctx Hcell #Hpk #Hlink #Ht".
iMod (public_open_aenc_fupd with "Hctx Hpk Hlink Ht") as "#Ho";
  first solve_ndisj.
case eL: (Spec.open skA t) => [u|];
case eR: (Spec.open skA' t') => [u'|]; iSimpl in "Ho".
- iModIntro. iFrame "Hcell". iRight. iExists u, u'. by iSplit; first by iPureIntro; split.
- iDestruct "Ho" as "[Hl _]".
  iDestruct "Hcell" as "[(_ & _ & tok & _)|(%pl & %pl' & _ & _ & tok & _ & #Hct & _)]".
  + by iMod (cell_unsealed_l (E:=⊤) _ ltac:(solve_ndisj) eL with "Hctx tok Hl") as "[]".
  + iMod (cell_challenge_l (E:=⊤) _ _ ltac:(solve_ndisj) eL with "Hctx tok Hl") as "[%Hu _]".
    move/Spec.open_aenc_key_Some: (eL) => Ht. subst t u.
    iDestruct "Hl" as "[Hl _]". iDestruct "Hct" as "[Hct _]".
    iDestruct (publicly_linked_in_l_agree with "Hl Hct") as %->.
    by rewrite (proj2 (Spec.open_aenc_key_Some _ _ _) eq_refl) in eR.
- iDestruct "Ho" as "[Hl _]".
  iDestruct "Hcell" as "[(_ & _ & _ & tok)|(%pl & %pl' & _ & _ & _ & tok & #Hct & _)]".
  + by iMod (cell_unsealed_r (E:=⊤) _ ltac:(solve_ndisj) eR with "Hctx tok Hl") as "[]".
  + iMod (cell_challenge_r (E:=⊤) _ _ ltac:(solve_ndisj) eR with "Hctx tok Hl") as "[%Hu _]".
    move/Spec.open_aenc_key_Some: (eR) => Ht'. subst t' u'.
    iDestruct "Hl" as "[_ Hl]". iDestruct "Hct" as "[_ Hct]".
    iDestruct (publicly_linked_in_r_agree with "Hl Hct") as %->.
    by rewrite (proj2 (Spec.open_aenc_key_Some _ _ _) eq_refl) in eL.
- iModIntro. iFrame "Hcell". iLeft. by iPureIntro; split.
Qed.

Lemma oracle_refinement adv adv' c c' skA skA' (lk lk' l l' : loc) :
  hypercryptis_ctx -∗
  lrel_attacker adv adv' -∗
  is_lock lk lk' (cell_inv skA skA' l l') -∗
  lrel_channel c c' -∗
  PUB⟨Spec.pkey skA, Spec.pkey skA'⟩ -∗
  publicly_linked (Spec.pkey skA) (Spec.pkey skA') -∗
  REL oracle adv c skA #lk #l << oracle adv' c' skA' #lk' #l' : ().
Proof.
iIntros "#Hctx #Hadv #Hlk #Hc #Hpk #Hlink".
iLöb as "IH".
rel_rec_l. rel_rec_r. rel_pures.
rel_apply (refines_recv with "Hc").
iIntros (t t') "#Ht" => /=. rel_pures.
rel_bind_l (acquire _ _). rel_bind_r (acquire _ _).
iApply (refines_bind _ _ _ (λ _ _, cell_inv skA skA' l l')%I).
{ iApply (refines_acquire with "Hadv Hlk"). by iIntros "$". }
iIntros (? ?) "Hcell" => /=. rel_pures.
rel_bind_l (match: open _ _ with SOME _ => _ | NONE => _ end)%E.
rel_bind_r (match: open _ _ with SOME _ => _ | NONE => _ end)%E.
iApply (refines_bind _ _ _ (λ v v', cell_inv skA skA' l l' ∗ lrel_term v v')%I
          with "[Hcell]").
{ rel_prims.
  iMod (oracle_open_refinement with "Hctx Hcell Hpk Hlink Ht")
    as "[Hcell [[-> ->]|(%u & %u' & [%eL %eR] & #Hu)]]".
  - rel_pures. rel_values. iModIntro. iFrame "Hcell".
    iApply lrel_term_intro. by rewrite public_TInt.
  - rewrite eL eR. rel_pures.
    iDestruct "Hcell" as "[(Hl & Hl' & seals & seals')|(%pl & %pl' & Hl & Hl' & seals & seals' & #Hsu & #Hstore & #Hct)]".
    + iDestruct "Hu" as "[#Hu|#Hin]"; last first.
      { by iMod (cell_unsealed_l (E:=⊤) _ ltac:(solve_ndisj) eL with "Hctx seals Hin") as "[]". }
      rel_load_l. rel_load_r. rel_pures. rel_values. iModIntro.
      iSplitL; first by iLeft; iFrame.
      by iApply lrel_term_intro.
    + set ct := TSeal (Spec.pkey skA) pl.
      set ct' := TSeal (Spec.pkey skA') pl'.
      iAssert (|={⊤}=> (⌜ct = t⌝ ∨ (⌜ct ≠ t⌝ ∗ PUB⟨u, u'⟩)) ∗
        term_token (Spec.pkey skA) (↑sealN ∖ ↑seal_namespace pl))%I
        with "[seals]" as "Htmp".
      { iDestruct "Hu" as "[#Hu|#Hin]".
        - iFrame. iModIntro. case: (decide (ct = t)) => [e|ne]; first by iLeft.
          iRight. by iSplit.
        - iMod (cell_challenge_l (E:=⊤) _ _ ltac:(solve_ndisj) eL with "Hctx seals Hin") as "[-> $]".
          iLeft. iPureIntro. move/Spec.open_aenc_key_Some: eL => ->.
          by rewrite /ct. }
      iMod "Htmp" as "[#Hcase seals]".
      rel_load_l. rel_load_r. rel_prims.
      iMod (public_part_bij' ct ct' t t' ltac:(solve_ndisj)
              with "Hctx Hct Ht") as %Hiff.
      iDestruct "Hcase" as "[%e|[%ne #Hu']]".
      * have e' : ct' = t' by apply Hiff.
        rewrite !bool_decide_eq_true_2 //.
        rel_pures. rel_values. iModIntro.
        iSplitL; first by iRight; iExists pl, pl'; iFrame "#∗".
        iApply lrel_term_intro. by rewrite public_TInt.
      * have ne' : ct' ≠ t' by rewrite -Hiff.
        rewrite !bool_decide_eq_false_2 //.
        rel_pures. rel_values. iModIntro.
        iSplitL; first by iRight; iExists pl, pl'; iFrame "#∗".
        by iApply lrel_term_intro. }
iIntros (? ?) "(Hcell & %res & %res' & -> & -> & #Hres)" => /=. rel_pures.
rel_bind_l (release _). rel_bind_r (release _).
iApply (refines_bind _ _ _ ()%lrel with "[Hcell]").
{ iApply (refines_release with "Hlk Hcell"). by iSplit. }
iIntros (? ?) "[-> ->]" => /=. rel_pures.
rel_apply (refines_send with "Hc Hres").
iIntros (? ?) "[-> ->]" => /=. rel_pures. by iApply "IH".
Qed.

Lemma alice_refinement (b b' : bool) :
  hypercryptis_ctx -∗
  REL alice b << alice b' : lrel_attacker → lrel_bool.
Proof.
iIntros "#Hctx". rewrite /alice /setup. rel_arrow_val. iIntros (adv adv') "#Hadv".
rel_pures.
rel_apply (refines_new_channel with "Hadv").
iIntros (chan_alice chan_alice') "#Hchan_alice". rel_pures.
rel_apply (refines_new_channel with "Hadv").
iIntros (chan_oracle chan_oracle') "#Hchan_oracle".
rel_pures.
have Hdisj : ∀ sk : aenc_key,
    seed_of_aenc_key sk ∉ ({[sk : term]} : gset term) ∧
    seed_of_aenc_key sk ∉ ({[Spec.pkey sk]} : gset term) ∧
    ({[sk : term]} : gset term) ## ({[Spec.pkey sk]} : gset term).
{ move=> sk. rewrite /Spec.pkey [term_of_aenc_key]unlock /=.
  have Hne : ∀ kt (t : term), t ≠ TKey kt t.
  { move=> kt t H. have := f_equal tsize H.
    rewrite (tsize_eq (TKey kt t)). lia. }
  have Hkt : ∀ t, TKey ADec t ≠ TKey AEnc t by congruence.
  set_solver. }
rel_apply_l (refines_mk_aenc_key_l _ _ (λ t, {[t]}) (λ t, {[t]}) _ Hdisj with "[//]");
  [solve_minted_iff.. |].
iIntros (skA) "%Hnonce_a #mint_skA token_a token_skA token_pkA".
rel_apply_r (refines_mk_aenc_key_r _ _ (λ t, {[t]}) (λ t, {[t]}) _ Hdisj with "[//]");
  [solve_minted_iff.. |].
iIntros (skA') "%Hnonce_a' #mint_spec_skA' token_spec_a token_spec_skA' token_spec_pkA'".
split_term_tokens. rel_prims.
iMod (public_secret_nonce_l (E:=⊤) Hnonce_a ltac:(solve_ndisj)
        with "Hctx token_a") as "[#secret_a token_a]".
rewrite (term_token_difference (seed_of_aenc_key skA) (↑storeN)
           (⊤ ∖ ↑hypercryptisN)); last solve_ndisj.
iDestruct "token_a" as "[token_store _]".
iMod (public_secret_nonce_r (E:=⊤) Hnonce_a' ltac:(solve_ndisj)
        with "Hctx token_spec_a") as "[#secret_a' _]".
iDestruct (term_token_split_l with "token_skA") as "(token_skA & _ & _)";
  first solve_not_TSeal.
iDestruct (term_token_spec_split_r with "token_spec_skA'") as "(token_spec_skA' & _ & _)";
  first solve_not_TSeal.
iMod (public_secret_step_l (E:=⊤) (is_immediate_subterm_aenc_key skA) ltac:(solve_ndisj)
        with "Hctx secret_a token_skA") as "#secret_skA".
iMod (public_secret_step_r (E:=⊤) (is_immediate_subterm_aenc_key skA') ltac:(solve_ndisj)
        with "Hctx secret_a' token_spec_skA'") as "#secret_skA'".
iDestruct (term_token_split_l with "token_pkA") as "(token_pkA & seals_a & holds_a & _)";
  first solve_not_TSeal.
iDestruct (term_token_spec_split_r with "token_spec_pkA'")
  as "(token_spec_pkA' & seals_a' & holds_a' & _)";
  first solve_not_TSeal.
iMod (public_publish (E:=⊤) ltac:(solve_ndisj)
        with "Hctx [] [] [] token_pkA token_spec_pkA'") as "[#elem_pkA #Hpub]".
{ iIntros "!> #elem". rewrite public_aenc_key. iRight.
  do 3 (iSplit; first done).
  by iApply secret_in_l_secret_in_r_linked. }
{ by rewrite [term_of_aenc_key]unlock. }
{ by rewrite [term_of_aenc_key]unlock. }
rel_alloc_l l as "Hl". rel_alloc_r l' as "Hl'".
rel_pures.
rel_bind_l (newlock _). rel_bind_r (newlock _).
iApply (refines_bind _ _ _ (λ v v', ∃ lk lk' : loc, ⌜v = #lk⌝ ∗ ⌜v' = #lk'⌝ ∗ is_lock lk lk' (cell_inv skA skA' l l'))%I
          with "[Hl Hl' seals_a seals_a']").
{ iApply (refines_newlock (cell_inv skA skA' l l') with "[Hl Hl' seals_a seals_a']").
  - iLeft. iFrame.
  - iIntros (lk lk') "#Hlk". iExists lk, lk'. by iFrame "#". }
iIntros (? ?) "(%lk & %lk' & -> & -> & #Hlk)" => /=.
rel_pures.
rel_bind_l (spawn _ _). rel_bind_r (spawn _ _).
iApply refines_bind.
{ iApply (refines_spawn with "Hadv"). rel_pures.
  iApply (oracle_refinement with "Hctx Hadv Hlk Hchan_oracle Hpub elem_pkA"). }
iIntros (? ?) "_" => /=.
rel_pures.
rel_apply (refines_send with "Hchan_alice Hpub").
iIntros (? ?) "[-> ->]"=> /=.
rel_pures. rel_prims.
rel_apply (refines_recv with "Hchan_alice").
iIntros (msg_0 msg_0') "#Hmsg_0"=> /=.
rel_pures.
rel_apply (refines_recv with "Hchan_alice").
iIntros (msg_1 msg_1') "#Hmsg_1"=> /=.
rel_pures.
rel_bind_l (if: _ then _ else _)%E.
rel_bind_r (if: _ then _ else _)%E.
iApply (refines_bind _ _ _ (λ v v', ∃ m m' : term, ⌜v = m⌝ ∧ ⌜v' = m'⌝ ∧ minted m ∧ minted_spec m')%I).
{ rewrite (public_minted msg_0) (public_minted msg_1).
  iDestruct "Hmsg_0" as "[? ?]".
  iDestruct "Hmsg_1" as "[? ?]".
  case: b; case: b'; rel_pures; rel_values.
  - iExists msg_0, msg_0'; iFrame "#"; eauto.
  - iExists msg_0, msg_1'; iFrame "#"; eauto.
  - iExists msg_1, msg_0'; iFrame "#"; eauto.
  - iExists msg_1, msg_1'; iFrame "#"; eauto. }
iIntros (? ?) "(%msg & %msg' & -> & -> & #mint_msg & #mint_spec_msg')"=> /=.
rel_pures.
rel_apply (refines_nondet_aenc skA skA' (N.@"m")
  with "Hctx mint_skA mint_spec_skA' elem_pkA [] mint_msg mint_spec_msg'").
{ by iApply secret_in_l_secret_in_r_linked. }
iIntros (p p') "_ _ _ _ upd". iModIntro. rel_pures.
(* Store the challenge and link it. *)
rel_bind_l (acquire _ _). rel_bind_r (acquire _ _).
iApply (refines_bind _ _ _ (λ _ _, cell_inv skA skA' l l')%I).
{ iApply (refines_acquire with "Hadv Hlk"). by iIntros "$". }
iIntros (? ?) "Hcell" => /=. rel_pures.
iDestruct "Hcell" as "[(Hl & Hl' & seals & seals')|(%pl1 & %pl1' & _ & _ & _ & _ & _ & #Hstore1 & _)]";
  last first.
{ by iDestruct (term_meta_token with "token_store Hstore1") as "[]". }
iMod (term_meta_set storeN () (↑storeN) (seed_of_aenc_key skA) ltac:(done)
        with "token_store") as "#Hstore".
rewrite (term_token_difference _ (↑seal_namespace p) (↑sealN));
  last by rewrite /seal_namespace; solve_ndisj.
rewrite (term_token_spec_difference _ (↑seal_namespace p') (↑sealN));
  last by rewrite /seal_namespace; solve_ndisj.
iDestruct "seals" as "[seal_p seals]". iDestruct "seals'" as "[seal_p' seals']".
iMod ("upd" $! ⊤ with "[] seal_p seal_p' [holds_a] [holds_a']")
  as "(_ & _ & #Hsu & #Hct)".
{ iPureIntro. solve_ndisj. }
{ iApply (term_token_drop with "holds_a"). solve_ndisj. }
{ iApply (term_token_spec_drop with "holds_a'"). solve_ndisj. }
rel_store_l. rel_store_r. rel_pures.
rel_bind_l (release _). rel_bind_r (release _).
iApply (refines_bind _ _ _ ()%lrel with "[Hl Hl' seals seals']").
{ iApply (refines_release with "Hlk [Hl Hl' seals seals']").
  - iRight. iExists p, p'. by iFrame "#∗".
  - by iSplit. }
iIntros (? ?) "[-> ->]". simpl. rel_pures.
rel_apply (refines_send with "Hchan_alice").
{ iNext. iExact "Hct". }
iIntros (? ?) "[-> ->]"=> /=.
rel_pures.
rel_apply (refines_recv with "Hchan_alice").
iIntros (guess guess') "#Hguess"=> /=.
rel_prims.
rel_values.
iMod (public_part_bij' (E:=⊤) (TInt 1) (TInt 1) guess guess'
        ltac:(solve_ndisj)
        with "Hctx [] Hguess") as %H.
{ by rewrite public_TInt. }
iModIntro. iExists (bool_decide (TInt 1 = guess)). iPureIntro.
split; first done. do 2 f_equal. by apply bool_decide_ext.
Qed.

End Game.

End CCA2.

(** IND-CCA2 as a contextual equivalence: with a decryption oracle for
    every ciphertext but the challenge, no well-typed context can tell which
    of the attacker's two messages Alice encrypts. *)
Theorem ind_cca2_game_ctx_equiv N b b' :
  ∅ ⊨ hypercryptis_game (alice N b) =ctx= hypercryptis_game (alice N b') :
      hypercryptis_game_ty TBool.
Proof.
by split;
  apply: (hypercryptis_ctx_refinement (Σ:=#[relocΣ; publicΣ])) => ? ? Δ;
  iIntros "#Hctx"; iApply (alice_refinement with "Hctx").
Qed.

Theorem ind_cca2_secure N b b' adv adv' σ :
  attacker_valid adv adv' →
  adequate NotStuck (alice N b adv)%E σ
    (λ v _, ∃ thp' h v',
       rtc erased_step ([(alice N b' adv')%E], σ) (of_val v' :: thp', h) ∧
       v = v').
Proof.
move=> ?; apply: (hypercryptis_adequacy (Σ:=#[relocΣ; publicΣ])) => // ? ?.
iIntros "#Hctx". rel_values. iIntros "!> !> %a %a' #Ha".
iApply (refines_wand with "[]").
{ iApply (refines_app with "[] []"); last by rel_values.
  by iApply alice_refinement. }
by iIntros (v v') "(%g & -> & ->) !>".
Qed.
