(** * Linear functionals on group terms

To show that a term is not spanned by the shares, we use a linear
functional that vanishes on the shares but not on the term.  Since it
vanishes on everything the shares span, the term cannot be among them.

- [Functionals]: a functional [φ] ([functional]) maps group terms to
  fractions.  It is linear over the constants, with
  [φ (t1 · t2) = φ t1 + φ t2] and [φ (t ^ e) = e · φ t] for constant [e],
  and vanishes on constant group terms.  So a functional that vanishes
  on some terms vanishes on every combination of them
  ([functional_prod_pow]).

- [Separation]: a functional that vanishes on the shares but not on a
  term [t] shows that [t] is not spanned by them
  ([functional_not_spanned]).  When the shares are independent, it also
  shows that they remain independent when [t] is added to them
  ([indep_extend]).

- [Atoms]: a functional sees a set of atoms ([sees]) when it vanishes on
  every group term that mentions none of them.  Such a functional keeps
  vanishing on the shares when we add a share that mentions none of the
  atoms it sees.

- [Logarithms]: [log_wit k t] is [log k t], the exponent of the base [k]
  in [t], as a fraction.  For instance, [log_wit k (g^a · k^3) = 3] and
  [log_wit k (g^a) = 0].  Multiplying terms adds these exponents, so
  [log_wit k] is linear.  When [k] is a variable, no constant group term
  has the base [k], so [log_wit k] vanishes on the constants and is a
  functional.  It separates a variable [k] that is not a group term from
  the shares that do not have it as a base: it vanishes on them but is
  [1] on [k] ([atom_not_spanned]).  For instance, a secret nonce [k] is
  not spanned by [g^a] and [g^b]. *)

From mathcomp Require Import ssreflect.
From Stdlib Require Import Ring Field.
From stdpp Require Import gmap.
From cryptis.lib Require Import frac.
From cryptis.core Require Import term.
From cryptis.hyper.core.group Require Import span.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Witness.

Add Field witness_field : (Frac.frac_field_theory (T := term)).

Implicit Types (W S : gset term) (c : term → term) (t r e w u a k : term).
Implicit Types φ ψ : term → tfrac.

Section Functionals.

Context (V : term → Prop).

Record functional φ : Prop := Functional {
  functional_TGMul t1 t2 : φ (TGMul t1 t2) = Frac.add (φ t1) (φ t2);
  functional_TExp t e :
    const_exp V e → φ (TExp t e) = Frac.mul (to_frac e) (φ t);
  functional_const r : const_group V r → φ r = Frac.zero;
}.

Lemma functional_TGInv φ t : functional φ → φ (TGInv t) = Frac.opp (φ t).
Proof.
move=> Hφ. have E := functional_TGMul Hφ (TGInv t) t.
rewrite TGMul_inv_r (functional_const Hφ (@const_group_TGOne V)) in E.
move: (φ (TGInv t)) (φ t) E => x y E.
have -> : x = Frac.add (Frac.add x y) (Frac.opp y) by ring.
by rewrite -E; ring.
Qed.

Lemma functional_prod_pow φ W c :
  functional φ →
  (∀ w, w ∈ W → const_exp V (c w) ∧ φ w = Frac.zero) →
  φ (prod_pow W id c) = Frac.zero.
Proof.
move=> Hφ. elim/(set_ind_L (C := gset term)): W => [|w W Hw IH] H.
{ by rewrite prod_pow_empty (functional_const Hφ (@const_group_TGOne V)). }
have [Hc Hz] := H w ltac:(set_solver).
rewrite prod_pow_insert // (functional_TGMul Hφ) (functional_TExp Hφ _ Hc) /=.
rewrite Hz IH.
- by ring.
- move=> w' Hw'. apply: H. set_solver.
Qed.

End Functionals.

Lemma functional_mono (V1 V2 : term → Prop) φ :
  (∀ x, V1 x → V2 x) → functional V1 φ → functional V2 φ.
Proof.
move=> H [Hm He Hp]. split => //.
- move=> t e /(const_exp_mono H). exact: He.
- move=> r /(const_group_mono H). exact: Hp.
Qed.

Section Separation.

Context (V : term → Prop).

Lemma functional_not_spanned (share : term → Prop) φ t :
  functional V φ →
  (∀ w, share w → φ w = Frac.zero) →
  φ t ≠ Frac.zero →
  ¬ spanned V share t.
Proof.
move=> Hφ Hu Ht [W [c [Hc Hp]]]. apply: Ht.
have E := functional_const Hφ Hp.
rewrite (functional_TGMul Hφ) (functional_TGInv _ Hφ) in E.
rewrite (functional_prod_pow Hφ) in E.
- move: (φ t) E => x E.
  have -> : x = Frac.add (Frac.add x (Frac.opp Frac.zero)) Frac.zero by ring.
  by rewrite E; ring.
- move=> w Hw. have [Hw' ?] := Hc w Hw. by split; last exact: Hu.
Qed.

Lemma indep_extend (share : term → Prop) ψ u :
  indep V share →
  functional V ψ →
  (∀ w, share w → ψ w = Frac.zero) →
  ψ u ≠ Frac.zero →
  indep V (λ w, share w ∨ w = u).
Proof.
move=> Hind Hψ Hu Hnz W c Hc Hp.
have Hold : ∀ W0, W0 ⊆ W → u ∉ W0 → const_group V (prod_pow W0 id c) →
  ∀ w, w ∈ W0 → c w = TZero.
{ move=> W0 Hsub Hn Hp0. apply: Hind => // w Hw.
  have [[?|?] ?] := Hc w ltac:(set_solver); last by subst; case: Hn.
  by split. }
case: (decide (u ∈ W)) => Huw; last by apply: Hold.
have EW : W = {[u]} ∪ (W ∖ {[u]}) by apply: union_difference_singleton_L.
have Hn0 : u ∉ W ∖ {[u]} by set_solver.
have Hz0 : ∀ w, w ∈ W ∖ {[u]} → const_exp V (c w) ∧ ψ w = Frac.zero.
{ move=> w Hw. have [[?|?] ?] := Hc w ltac:(set_solver); last set_solver.
  by split; last exact: Hu. }
have Hcu : c u = TZero.
{ have E := functional_const Hψ Hp.
  rewrite EW prod_pow_insert // (functional_TGMul Hψ) in E.
  rewrite (functional_TExp Hψ _ (proj2 (Hc u Huw))) /= in E.
  rewrite (functional_prod_pow Hψ Hz0) in E.
  have Em : Frac.mul (to_frac (c u)) (ψ u) = Frac.zero by rewrite -E; ring.
  apply: to_frac_eq0. exact: Frac.mul_eq0_l Em Hnz. }
have El : prod_pow W id c = prod_pow (W ∖ {[u]}) id c.
{ by rewrite {1}EW prod_pow_insert // /= Hcu TExp_TZero TGMul_unit_l. }
move=> w Hw. case: (decide (w = u)) => [->|Hne]; first done.
apply: (Hold (W ∖ {[u]})); [set_solver|done|by rewrite -El|set_solver].
Qed.

End Separation.

Section Atoms.

Definition sees φ S : Prop :=
  ∀ t, (∀ a, a ∈ S → a ∉ group_atoms t) → φ t = Frac.zero.

End Atoms.

Section Logarithms.

Context (k : term).

Definition log_wit t : tfrac := to_frac (log k t).

Lemma log_wit_TGMul t1 t2 :
  log_wit (TGMul t1 t2) = Frac.add (log_wit t1) (log_wit t2).
Proof. exact: to_frac_log_TGMul. Qed.

Lemma log_wit_TExp t e : log_wit (TExp t e) = Frac.mul (log_wit t) (to_frac e).
Proof. exact: to_frac_log_TExp. Qed.

Lemma log_wit_not_base t : k ∉ bases t → log_wit t = Frac.zero.
Proof. by move=> Hk; rewrite /log_wit log_not_base // to_frac_TZero. Qed.

Lemma log_wit_group_atoms a t : a ∈ Frac.vars (log_wit t) → a ∈ group_atoms t.
Proof.
move=> ha. apply/elem_of_group_atoms; right. apply/elem_of_log_atoms.
exists k; split; last done.
apply: dec_stable => Hk. move: ha; rewrite log_wit_not_base //.
exact: Frac.vars_zero.
Qed.

Lemma log_wit_self : negb (is_dh k) → log_wit k = Frac.one.
Proof.
by move=> Hk; rewrite /log_wit to_frac_log_atom // bool_decide_eq_true_2.
Qed.

Lemma log_wit_TExp_base e : negb (is_dh k) → log_wit (TExp k e) = to_frac e.
Proof. by move=> Hk; rewrite log_wit_TExp log_wit_self //; ring. Qed.

Lemma functional_log_wit (V : term → Prop) : V k → functional V log_wit.
Proof.
move=> hk; split.
- exact: log_wit_TGMul.
- by move=> t e _; rewrite log_wit_TExp; ring.
- move=> r hr; apply: log_wit_not_base => Hk.
  apply: (hr k) hk. apply/elem_of_group_atoms. by left.
Qed.

Lemma sees_log_wit : sees log_wit {[k]}.
Proof.
move=> t ht; apply: log_wit_not_base => Hk.
apply: (ht k); first set_solver. apply/elem_of_group_atoms. by left.
Qed.

End Logarithms.

Lemma atom_not_spanned (V share : term → Prop) t :
  V t → negb (is_dh t) → (∀ w, share w → t ∉ bases w) →
  ¬ spanned V share t.
Proof.
move=> HV Ht Hs. apply: (@functional_not_spanned V share (log_wit t)).
- exact: functional_log_wit.
- move=> w /Hs. exact: log_wit_not_base.
- rewrite log_wit_self //. exact: Frac.one_neq0.
Qed.

End Witness.
