(** * Constants and combinations of shares

Group terms form a vector space whose scalars are exponents:
multiplication is vector addition, and exponentiation is scaling.  We
designate some atoms as variables, such as the secrets [a] and [b], and
call the terms that mention no variable constants.  Given some group
terms, which we call shares after the key shares [g^a] and [g^b] of a
Diffie-Hellman exchange, we ask which group terms are spanned by them
over the constants.  Whatever the attacker computes from the shares is
spanned by them, so a term that is not spanned, such as the key
[g^(a·b)], stays out of its reach.

- [Products]: [prod_pow W f c] is the product of the powers [f w ^ c w]
  over [w ∈ W].  We call it a combination of the terms [f w], with
  coefficients [c w].  For instance, [x^2 · y^3] is a combination of [x]
  and [y] with coefficients [2] and [3].

  For fixed [W] and [f], [prod_pow W f] is linear in the coefficients.
  Linearity only relates combinations of the same terms.  To multiply
  combinations of different terms, we first add to each the terms it
  lacks, with coefficient zero ([zero_ext]).  For instance, to multiply
  [x^2 · y^3] by [y · z], we write them as [x^2 · y^3 · z^0] and
  [x^0 · y · z].

  When the terms [f w] are distinct atoms, the coefficient [c w] is the
  logarithm of the combination at [f w].  Conversely, every group term is
  the combination of its bases, with its logarithms as coefficients
  ([prod_pow_bases]).

- [Constants]: an exponent is constant when none of its atoms is a
  variable ([const_exp]).  Likewise, a group term is constant when none
  of its bases, and none of the atoms of its logarithms, is a variable
  ([const_group]).  Constant exponents form a subfield.  Constant group
  terms form a subgroup, closed under constant powers.

- [Spanned]: a group term is spanned by the shares when it is a
  combination of shares with constant coefficients, times a constant
  group term ([spanned]).  For instance, with a public nonce [n],
  [g^(a·n) · g^n] is spanned by [g^a], as [(g^a)^n · g^n].  The key
  [g^(a·b)] is not spanned by [g^a] and [g^b].

- [Independence]: the shares are dependent when some combination of them
  with a nonzero coefficient is constant, and independent ([indep])
  otherwise.  For example, the shares [g^a] and [g^(2a)] are dependent:
  with coefficients [2] and [-1], the combination is
  [(g^a)^2 · (g^(2a))^(-1) = g^(2a) · g^(-2a) = 1].

  When the shares are independent, a spanned term can be written in only
  one way: its coefficients and the constant group term that multiplies
  them are determined ([spanned_unique]).  In particular, a constant atom
  is spanned only with zero coefficients ([indep_atom]). *)

From mathcomp Require Import ssreflect.
From Stdlib Require Import Ring Field.
From stdpp Require Import gmap.
From cryptis.lib Require Import frac.
From cryptis.core Require Import term.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Span.

Add Field span_field : (Frac.frac_field_theory (T := term)).

Implicit Types (W : gset term) (f c : term → term) (t r e k w : term).

Section Products.

Definition prod_pow W f c : term :=
  set_fold (λ w acc, TGMul (TExp (f w) (c w)) acc) TGOne W.

Lemma prod_pow_empty f c : prod_pow ∅ f c = TGOne.
Proof. by rewrite /prod_pow set_fold_empty. Qed.

Lemma prod_pow_insert W f c w :
  w ∉ W → prod_pow ({[w]} ∪ W) f c = TGMul (TExp (f w) (c w)) (prod_pow W f c).
Proof.
move=> Hw; rewrite /prod_pow.
rewrite (set_fold_disj_union_strong (=)); [|
  by move=> x1 x2 b ???; rewrite !TGMulA (TGMulC (TExp (f x1) _))|set_solver].
rewrite set_fold_singleton. apply: set_fold_comm_acc => x y.
by rewrite !TGMulA (TGMulC (TExp (f x) _)).
Qed.

Lemma prod_pow_ext W f1 f2 c1 c2 :
  (∀ w, w ∈ W → TExp (f1 w) (c1 w) = TExp (f2 w) (c2 w)) →
  prod_pow W f1 c1 = prod_pow W f2 c2.
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH] E.
  by rewrite !prod_pow_empty.
rewrite !prod_pow_insert // E ?IH //; set_solver.
Qed.

Lemma prod_pow_zero W f c :
  (∀ w, w ∈ W → c w = TZero) → prod_pow W f c = TGOne.
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH] E.
  by rewrite prod_pow_empty.
rewrite prod_pow_insert // (E w); last set_solver.
rewrite TExp_TZero TGMul_unit_l IH // => w' Hw'. apply: E. set_solver.
Qed.

Lemma prod_pow_disj_union W1 W2 f c :
  W1 ## W2 → prod_pow (W1 ∪ W2) f c = TGMul (prod_pow W1 f c) (prod_pow W2 f c).
Proof.
elim/(set_ind_L (C := gset term)): W1 => [|w W1 Hw IH] Hdisj.
  by rewrite left_id_L prod_pow_empty TGMul_unit_l.
rewrite -assoc_L !prod_pow_insert ?IH -?TGMulA //; set_solver.
Qed.

Lemma prod_pow_TGMul W f c1 c2 :
  TGMul (prod_pow W f c1) (prod_pow W f c2) =
  prod_pow W f (λ w, TSum (c1 w) (c2 w)).
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH].
  by rewrite !prod_pow_empty TGMul_unit_l.
rewrite !prod_pow_insert // TExp_TSum -IH.
rewrite -!TGMulA; f_equal. rewrite !TGMulA; f_equal. exact: TGMulC.
Qed.

Lemma prod_pow_TGInv W f c :
  TGInv (prod_pow W f c) = prod_pow W f (λ w, TOpp (c w)).
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH].
  by rewrite !prod_pow_empty TGInv_TGOne.
by rewrite !prod_pow_insert // TGInv_TGMul IH TExp_TOpp.
Qed.

Definition zero_ext W1 c w : term :=
  if bool_decide (w ∈ W1) then c w else TZero.

Lemma prod_pow_zero_ext W1 W f c :
  W1 ⊆ W → prod_pow W f (zero_ext W1 c) = prod_pow W1 f c.
Proof.
move=> Hsub. rewrite (union_difference_L W1 W) // prod_pow_disj_union;
  last set_solver.
rewrite (prod_pow_zero (W := W ∖ W1)); last first.
  by move=> w /elem_of_difference [_ Hw]; rewrite /zero_ext bool_decide_false.
rewrite TGMul_unit_r. apply: prod_pow_ext => w Hw.
by rewrite /zero_ext bool_decide_true.
Qed.

Lemma prod_pow_set_map W fw g f c :
  (∀ w, w ∈ W → g (fw w) = w) →
  prod_pow W (λ w, f (fw w)) c = prod_pow (set_map fw W) f (λ w', c (g w')).
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH] Hg.
  by rewrite set_map_empty !prod_pow_empty.
have Hfw : fw w ∉ set_map (D := gset term) fw W.
{ move=> /elem_of_map [w0 [E Hw0]].
  have := Hg w0 ltac:(set_solver). rewrite -E Hg; last set_solver.
  by move=> ?; subst w0. }
rewrite set_map_union_L set_map_singleton_L !prod_pow_insert // Hg;
  last set_solver.
by rewrite IH // => w' Hw'; apply: Hg; set_solver.
Qed.

Lemma prod_pow_singleton w f c : prod_pow {[w]} f c = TExp (f w) (c w).
Proof. by rewrite /prod_pow set_fold_singleton TGMul_unit_r. Qed.

Lemma prod_pow_TExp W f c e :
  TExp (prod_pow W f c) e = prod_pow W f (λ w, TMul (c w) e).
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH].
  by rewrite !prod_pow_empty TExp_TGOne.
by rewrite !prod_pow_insert // TExp_TGMul TExpA IH.
Qed.

Lemma log_prod_pow_out W f c k :
  (∀ w, w ∈ W → negb (is_dh (f w)) ∧ f w ≠ k) →
  log k (prod_pow W f c) = TZero.
Proof.
elim/(set_ind_L (C := gset term)): W => [|w W Hw IH] H.
  by rewrite prod_pow_empty log_TGOne.
rewrite prod_pow_insert // log_TGMul IH;
  last by move=> ? ?; apply: H; set_solver.
have [Hd Hk] := H w ltac:(set_solver).
by rewrite log_TExp_atom // bool_decide_eq_false_2 // TSum_zero_l.
Qed.

Lemma log_prod_pow_in W f c w :
  (∀ w, w ∈ W → negb (is_dh (f w))) →
  (∀ w1 w2, w1 ∈ W → w2 ∈ W → f w1 = f w2 → w1 = w2) → w ∈ W →
  log (f w) (prod_pow W f c) = c w.
Proof.
elim/(set_ind_L (C := gset term)): W => [|w0 W Hw0 IH] Hd Hi Hw.
  by rewrite elem_of_empty in Hw.
rewrite prod_pow_insert // log_TGMul log_TExp_atom;
  last by apply: Hd; set_solver.
case: (decide (w = w0)) => [->|Hne].
- rewrite bool_decide_eq_true_2 // log_prod_pow_out ?TSum_zero_r //.
  move=> y Hy. split; first by apply: Hd; set_solver.
  move=> /(Hi y w0 ltac:(set_solver) ltac:(set_solver)) ?. set_solver.
- rewrite bool_decide_eq_false_2; last first.
  { by move=> /(Hi w0 w ltac:(set_solver) ltac:(set_solver)) ?; subst. }
  rewrite TSum_zero_l IH //; first by move=> ? ?; apply: Hd; set_solver.
  + move=> ? ? ? ?. apply: Hi; set_solver.
  + set_solver.
Qed.

Lemma prod_pow_bases t W f :
  (∀ k, k ∈ bases t ↔ ∃ w, w ∈ W ∧ k = f w) →
  (∀ w1 w2, w1 ∈ W → w2 ∈ W → f w1 = f w2 → w1 = w2) →
  t = prod_pow W f (λ w, log (f w) t).
Proof.
move=> HW Hi. have Hd : ∀ w, w ∈ W → negb (is_dh (f w)).
{ move=> w Hw. apply: (@log_neq0_Ndh _ t).
  apply/elem_of_bases/HW. by exists w. }
apply: log_inj => k. case: (decide (k ∈ bases t)) => Hk.
- case/HW: (Hk) => [w [Hw ->]]. by rewrite log_prod_pow_in.
- rewrite log_not_base // log_prod_pow_out //.
  move=> w Hw. split; first exact: Hd. move=> E; apply: Hk; apply/HW.
  by exists w.
Qed.

End Products.

Section Constants.

Context (V : term → Prop).

Definition const_exp e : Prop := ∀ x, x ∈ atoms e → ¬ V x.

Definition const_group t : Prop := ∀ x, x ∈ group_atoms t → ¬ V x.

#[local] Lemma const_exp_all_vars e :
  const_exp e ↔ Frac.all_vars (λ x, ¬ V x) (to_frac e).
Proof.
by rewrite /const_exp Frac.all_vars_iff; setoid_rewrite elem_of_atoms_frac.
Qed.

Lemma const_exp_TZero : const_exp TZero.
Proof. rewrite const_exp_all_vars to_frac_TZero. exact: Frac.all_vars_zero. Qed.

Lemma const_exp_TSum e1 e2 :
  const_exp e1 → const_exp e2 → const_exp (TSum e1 e2).
Proof.
rewrite !const_exp_all_vars to_frac_TSum. exact: Frac.all_vars_add.
Qed.

Lemma const_exp_TOpp e : const_exp e → const_exp (TOpp e).
Proof. rewrite !const_exp_all_vars to_frac_TOpp. exact: Frac.all_vars_opp. Qed.

Lemma const_exp_TOne : const_exp TOne.
Proof. rewrite const_exp_all_vars to_frac_TOne. exact: Frac.all_vars_one. Qed.

Lemma const_exp_TMul e1 e2 :
  const_exp e1 → const_exp e2 → const_exp (TMul e1 e2).
Proof.
rewrite !const_exp_all_vars to_frac_TMul. exact: Frac.all_vars_mul.
Qed.

Lemma const_exp_TInv e : const_exp e → const_exp (TInv e).
Proof. rewrite !const_exp_all_vars to_frac_TInv. exact: Frac.all_vars_inv. Qed.

#[local] Lemma const_group_log t :
  const_group t ↔ ∀ k, (¬ V k ∨ log k t = TZero) ∧ const_exp (log k t).
Proof.
split.
- move=> H k. case: (decide (k ∈ bases t)) => Hk.
  + split; first by left; apply: H; apply/elem_of_group_atoms; left.
    move=> x Hx. apply: H. apply/elem_of_group_atoms; right.
    apply/elem_of_log_atoms. by exists k.
  + rewrite log_not_base //. split; [by right|exact: const_exp_TZero].
- move=> H x /elem_of_group_atoms [Hx|/elem_of_log_atoms [k [_ Hx]]].
  + have [[?|E] _] := H x; first done.
    by move/elem_of_bases: Hx; rewrite E to_frac_TZero.
  + by have [_ He] := H k; apply: He.
Qed.

Lemma const_group_TGOne : const_group TGOne.
Proof. by move=> x; rewrite group_atoms_TGOne elem_of_nil. Qed.

Lemma const_group_TGMul t1 t2 :
  const_group t1 → const_group t2 → const_group (TGMul t1 t2).
Proof.
rewrite !const_group_log => H1 H2 k. rewrite log_TGMul.
have [[?|E1] ?] := H1 k; have [[?|E2] ?] := H2 k;
  (split; [|exact: const_exp_TSum]); try by left.
by right; rewrite E1 E2 TSum_zero_l.
Qed.

Lemma const_group_TGInv t : const_group t → const_group (TGInv t).
Proof.
rewrite !const_group_log => H k. rewrite log_TGInv.
have [[?|E] ?] := H k; (split; [|exact: const_exp_TOpp]); first by left.
right; apply: to_frac_inj.
by rewrite to_frac_TOpp E to_frac_TZero Frac.opp_zero.
Qed.

Lemma const_group_TExp t e :
  const_group t → const_exp e → const_group (TExp t e).
Proof.
rewrite !const_group_log => H He k. rewrite log_TExp.
have [[?|E] ?] := H k; (split; [|exact: const_exp_TMul]); first by left.
right; apply: to_frac_inj.
by rewrite to_frac_TMul E to_frac_TZero; ring.
Qed.

End Constants.

Lemma const_exp_mono (V1 V2 : term → Prop) e :
  (∀ x, V1 x → V2 x) → const_exp V2 e → const_exp V1 e.
Proof. move=> H He x Hx Hh. exact: He x Hx (H x Hh). Qed.

Lemma const_group_mono (V1 V2 : term → Prop) r :
  (∀ x, V1 x → V2 x) → const_group V2 r → const_group V1 r.
Proof. move=> H Hr x Hx Hh. exact: Hr x Hx (H x Hh). Qed.

Section Spanned.

Context (V share : term → Prop).

Definition spanned t : Prop :=
  ∃ W c, (∀ w, w ∈ W → share w ∧ const_exp V (c w)) ∧
    const_group V (TGMul t (TGInv (prod_pow W id c))).

Lemma spanned_intro W c r :
  (∀ w, w ∈ W → share w ∧ const_exp V (c w)) → const_group V r →
  spanned (TGMul (prod_pow W id c) r).
Proof.
move=> Hc Hr. exists W, c. split; first done.
rewrite (TGMulC (prod_pow _ _ _)) -TGMulA (TGMulC (prod_pow _ _ _)).
by rewrite TGMul_inv_r TGMul_unit_r.
Qed.

End Spanned.

Section Independence.

Context (V share : term → Prop).

Definition indep : Prop :=
  ∀ W c, (∀ w, w ∈ W → share w ∧ const_exp V (c w)) →
  const_group V (prod_pow W id c) → ∀ w, w ∈ W → c w = TZero.

Lemma spanned_unique W c1 c2 r1 r2 :
  indep →
  (∀ w, w ∈ W → share w ∧ const_exp V (c1 w) ∧ const_exp V (c2 w)) →
  const_group V r1 → const_group V r2 →
  TGMul (prod_pow W id c1) r1 = TGMul (prod_pow W id c2) r2 →
  (∀ w, w ∈ W → c1 w = c2 w) ∧ r1 = r2.
Proof.
move=> Hind Hc Hr1 Hr2 E.
have Ed : prod_pow W id (λ w, TSum (c1 w) (TOpp (c2 w))) =
  TGMul r2 (TGInv r1).
{ by rewrite -prod_pow_TGMul -prod_pow_TGInv; apply: TGMul_div. }
set d := λ w, TSum (c1 w) (TOpp (c2 w)).
have Hd : ∀ w, w ∈ W → share w ∧ const_exp V (d w).
{ move=> w Hw. have [? [? ?]] := Hc w Hw. split; first done.
  by apply: const_exp_TSum; last apply: const_exp_TOpp. }
have Hpd : const_group V (prod_pow W id d).
{ rewrite Ed. apply: const_group_TGMul => //. exact: const_group_TGInv. }
have Hz : ∀ w, w ∈ W → c1 w = c2 w.
{ move=> w Hw. apply: to_frac_inj.
  have := Hind W d Hd Hpd w Hw.
  move=> /(f_equal to_frac). rewrite to_frac_TSum to_frac_TOpp to_frac_TZero.
  move: (to_frac (c1 w)) (to_frac (c2 w)) => a b Hab.
  have -> : a = Frac.add (Frac.add a (Frac.opp b)) b by ring.
  by rewrite Hab; ring. }
split; first done.
have El : prod_pow W id c1 = prod_pow W id c2.
{ by apply: prod_pow_ext => w Hw; rewrite Hz. }
by move: E; rewrite El => /TGMul_inj_l.
Qed.

Lemma indep_atom W c r t :
  indep → negb (is_dh t) → ¬ V t →
  (∀ w, w ∈ W → share w ∧ const_exp V (c w)) → const_group V r →
  t = TGMul (prod_pow W id c) r → ∀ w, w ∈ W → c w = TZero.
Proof.
move=> Hind Ht HVt Hc Hr E.
have Ht' : const_group V t.
{ move=> x /elem_of_group_atoms [|/elem_of_log_atoms [k [Hk Hx]]].
  - by rewrite bases_atom // => /elem_of_singleton ->.
  - move: Hk Hx. rewrite bases_atom // => /elem_of_singleton ->.
    by rewrite (log_atom t Ht) bool_decide_eq_true_2 // atoms_TOne
      elem_of_nil. }
have [] := @spanned_unique W c (λ _, TZero) r t Hind _ Hr Ht' _.
- move=> w Hw. have [? ?] := Hc w Hw. do 2!split => //.
  exact: const_exp_TZero.
- rewrite (@prod_pow_zero W _ (λ _, TZero)) // TGMul_unit_l. by rewrite E.
- by [].
Qed.

End Independence.

Lemma indep_mono (V1 V2 share : term → Prop) :
  (∀ x, V1 x → V2 x) → indep V1 share → indep V2 share.
Proof.
move=> H Hind W c Hc Hp. apply: Hind.
- move=> w Hw. have [? ?] := Hc w Hw. split => //. exact: const_exp_mono H _.
- exact: const_group_mono H Hp.
Qed.

Lemma indep_sub (V share1 share2 : term → Prop) :
  (∀ x, share1 x → share2 x) → indep V share2 → indep V share1.
Proof.
move=> H Hind W c Hc. apply: Hind => w Hw. have [? ?] := Hc w Hw.
by split; first exact: H.
Qed.

End Span.
