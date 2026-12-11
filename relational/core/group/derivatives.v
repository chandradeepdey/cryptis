(** * Derivatives of exponents

[log_wit g] does not separate the key [g^(a·b)] from the shares [g^a] and
[g^b]: all three have the base [g], so it vanishes on none of them.  To
look inside the exponents, we take their partial derivatives with
respect to the variables.

- [Polynomials]: we compute the partial derivative of a polynomial with
  respect to [x] ([pderiv]) with dual numbers.  These are expressions
  [a + b·ε], where [a] and [b] are fractions and [ε] is a formal symbol:
  we compute with it as with a variable, except that we replace [ε²] by
  [0].  For instance, [(a + b·ε)·(c + d·ε)] is
  [a·c + (a·d + b·c)·ε + b·d·ε² = a·c + (a·d + b·c)·ε], which follows the
  product rule.

  Substituting [x + ε] for [x] in a polynomial [p] and expanding gives
  [p(x + ε) = p + (∂p/∂x)·ε]: in the Taylor expansion of [p] around [x],
  every term after the first-order one has a factor [ε²], which is [0].
  So the coefficient of [ε] in [p(x + ε)] is the derivative.  For
  instance, [(x + ε)²·y = x²·y + 2x·y·ε], so [∂(x²·y)/∂x = 2x·y].
  Computing derivatives this way is known as forward-mode automatic
  differentiation.

  We represent [a + b·ε] as the pair [(a, b)], evaluate [p] with [x]
  sent to [(x, 1)] and every other atom [y] to [(y, 0)], and take the
  second component.  Each step of the evaluation produces the pair of a
  subexpression and its derivative, since sums and products of pairs
  follow the sum and product rules.  For the same reason, [pderiv] obeys
  these rules without further work.

- [Fractions]: [deriv x f] is the partial derivative [∂f/∂x], computed
  from the numerator and denominator of [f] by the quotient rule
  ([qderiv]).  The quotient rule gives the same result for every way of
  writing [f] as a quotient of polynomials ([qderiv_eq]), so [deriv] can
  be computed from any such quotient ([deriv_make]).  [deriv] follows the
  rules of differentiation for every field operation.

- [Witnesses]: [share_wit k a] is the partial derivative [∂/∂a] of
  [log_wit k], and [key_wit k a b] its second partial derivative
  [∂²/∂a∂b].  When [a] and [b] are variables, both are functionals: the
  derivative of a sum is the sum of the derivatives, and a constant
  exponent does not mention [a] or [b], so it factors out.
  [share_wit k a] sees [a], and [key_wit k a b] sees [a] and [b]: if
  these do not occur in a term, the derivative is zero.

  For instance, on [g^a], [g^b] and [g^(a·b)], [log_wit g] is [a], [b]
  and [a·b]; [share_wit g a] is [1], [0] and [b]; and [key_wit g a b] is
  [0], [0] and [1].  Only [key_wit g a b] vanishes on both shares but not
  on the key, so it shows that the key is not spanned by the shares.

- [Values]: the example holds for any base [k] that is not a group term,
  with nonces as exponents ([share_wit_self], [share_wit_nonce],
  [key_wit_share], [key_wit_key]). *)

From mathcomp Require Import ssreflect.
From Stdlib Require Import Ring Field.
From stdpp Require Import gmap.
From cryptis.lib Require Import mset sms poly poly_gcd frac.
From cryptis.core Require Import term.
From cryptis.hyper.core.group Require Import span functional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Derivatives.

Add Field deriv_field : (Frac.frac_field_theory (T := term)).

Implicit Types (x y a b c e k t r : term) (p q : Poly.poly term) (f g : tfrac).

Section Polynomials.

Abbreviation dual := (tfrac * tfrac)%type.

Definition dual_add (u v : dual) : dual :=
  (Frac.add u.1 v.1, Frac.add u.2 v.2).
Definition dual_mul (u v : dual) : dual :=
  (Frac.mul u.1 v.1, Frac.add (Frac.mul u.1 v.2) (Frac.mul u.2 v.1)).
Definition dual_opp (u : dual) : dual := (Frac.opp u.1, Frac.opp u.2).
Definition dual_zero : dual := (Frac.zero, Frac.zero).
Definition dual_one : dual := (Frac.one, Frac.zero).

#[local] Instance dual_is_ring :
  Poly.IsRing (=@{dual}) dual_zero dual_one dual_add dual_mul dual_opp.
Proof.
split=> *;
  repeat match goal with u : dual |- _ => destruct u end;
  rewrite /dual_add /dual_mul /dual_opp /dual_zero /dual_one /=; f_equal; ring.
Qed.

#[local] Instance dual_add_proper : Proper ((=) ==> (=) ==> (=)) dual_add.
Proof. by move=> ?? -> ?? ->. Qed.
#[local] Instance dual_mul_proper : Proper ((=) ==> (=) ==> (=)) dual_mul.
Proof. by move=> ?? -> ?? ->. Qed.
#[local] Instance dual_opp_proper : Proper ((=) ==> (=)) dual_opp.
Proof. by move=> ?? ->. Qed.

Definition dual_var x y : dual :=
  (Frac.var y, if bool_decide (y = x) then Frac.one else Frac.zero).

Definition dual_eval x p : dual :=
  Poly.eval dual_add dual_zero dual_opp dual_mul dual_one (dual_var x) p.

Definition pderiv x p : tfrac := (dual_eval x p).2.

Lemma dual_eval_fst x p : (dual_eval x p).1 = Frac.of_poly p.
Proof.
rewrite /dual_eval
  (Poly.eval_hom fst _ _ _ _ _ Frac.add Frac.opp Frac.mul _ Frac.var) //.
exact: Frac.peval_var.
Qed.

Lemma pderiv_add x p q :
  pderiv x (p + q)%P = Frac.add (pderiv x p) (pderiv x q).
Proof. by rewrite /pderiv /dual_eval (Poly.eval_add (R := eq)). Qed.

Lemma pderiv_opp x p : pderiv x (- p)%P = Frac.opp (pderiv x p).
Proof. by rewrite /pderiv /dual_eval (Poly.eval_opp (R := eq)). Qed.

Lemma pderiv_mul x p q :
  pderiv x (p * q)%P =
  Frac.add (Frac.mul (Frac.of_poly p) (pderiv x q))
    (Frac.mul (pderiv x p) (Frac.of_poly q)).
Proof.
rewrite /pderiv {1}/dual_eval (Poly.eval_mul (R := eq)) /=.
by rewrite -/(dual_eval x p) -/(dual_eval x q) !dual_eval_fst.
Qed.

Lemma pderiv_zero x : pderiv x Poly.zero = Frac.zero.
Proof. by rewrite /pderiv /dual_eval Poly.eval_zero. Qed.

Lemma pderiv_one x : pderiv x Poly.one = Frac.zero.
Proof. by rewrite /pderiv /dual_eval Poly.eval_one. Qed.

Lemma pderiv_var x y :
  pderiv x (Poly.var y) = if bool_decide (y = x) then Frac.one else Frac.zero.
Proof. by rewrite /pderiv /dual_eval Poly.eval_var. Qed.

Lemma pderiv_const x p : x ∉ Poly.vars p → pderiv x p = Frac.zero.
Proof.
move=> xp; rewrite /pderiv /dual_eval.
apply: (Poly.eval_ind (λ u : dual, u.2 = Frac.zero)) => //=.
- move=> m y mp ym; rewrite bool_decide_eq_false_2 // => e; apply: xp.
  by apply/Poly.elem_of_vars; exists m; rewrite -e.
- by move=> u v -> ->; ring.
- by move=> u ->; ring.
- by move=> u v -> ->; ring.
Qed.

Lemma all_vars_pderiv (P : term → Prop) x p :
  (∀ y, y ∈ Poly.vars p → P y) → Frac.all_vars P (pderiv x p).
Proof.
move=> h; rewrite /pderiv.
suff [] : Frac.all_vars P (dual_eval x p).1 ∧
  Frac.all_vars P (dual_eval x p).2 by [].
rewrite /dual_eval.
apply: (Poly.eval_ind (λ u : dual, Frac.all_vars P u.1 ∧ Frac.all_vars P u.2)).
- by split; apply: Frac.all_vars_zero.
- by split; [apply: Frac.all_vars_one|apply: Frac.all_vars_zero].
- move=> m y mp ym; split; first by apply: Frac.all_vars_var; apply: h;
    apply/Poly.elem_of_vars; exists m.
  rewrite /dual_var /=; case: bool_decide;
    [exact: Frac.all_vars_one|exact: Frac.all_vars_zero].
- by move=> u v [? ?] [? ?]; split; apply: Frac.all_vars_add.
- by move=> u [? ?]; split; apply: Frac.all_vars_opp.
- move=> u v [? ?] [? ?]; split; rewrite /=; first exact: Frac.all_vars_mul.
  by apply: Frac.all_vars_add; apply: Frac.all_vars_mul.
Qed.

End Polynomials.

Section Fractions.

Definition qderiv x p q : tfrac :=
  Frac.div (Frac.sub (Frac.mul (pderiv x p) (Frac.of_poly q))
                     (Frac.mul (Frac.of_poly p) (pderiv x q)))
           (Frac.mul (Frac.of_poly q) (Frac.of_poly q)).

Definition deriv x f : tfrac := qderiv x (Frac.num f) (Frac.den f).

Lemma qderiv_eq x p q p' q' :
  q ≠ Poly.zero → q' ≠ Poly.zero → (p * q' = p' * q)%P →
  qderiv x p q = qderiv x p' q'.
Proof.
move=> /Frac.of_poly_neq0 nq /Frac.of_poly_neq0 nq' e.
have ed := f_equal (pderiv x) e; rewrite !pderiv_mul in ed.
move/(f_equal Frac.of_poly): e; rewrite !Frac.of_poly_mul.
rewrite /qderiv; move: ed nq nq'.
move: (Frac.of_poly p) (Frac.of_poly q) (Frac.of_poly p') (Frac.of_poly q').
move: (pderiv x p) (pderiv x q) (pderiv x p') (pderiv x q').
move=> dp dq dp' dq' P Q P' Q' ed nq nq' e.
have eP' : P' = (P * Q' / Q)%F by rewrite e; field.
have edP' : dp' = ((dp * Q' + P * dq' - P' * dq) / Q)%F.
{ have -> : dp' = (dp' * Q / Q)%F by field.
  have -> : (dp' * Q = P' * dq + dp' * Q - P' * dq)%F by ring.
  by rewrite -ed; f_equal; ring. }
by rewrite edP' eP'; field.
Qed.

Lemma deriv_make x p q : q ≠ Poly.zero → deriv x (Frac.make p q) = qderiv x p q.
Proof.
move=> nq; apply: qderiv_eq => //; first exact: Frac.den_neq0.
exact: Frac.make_spec.
Qed.

Lemma deriv_of_poly x p : deriv x (Frac.of_poly p) = pderiv x p.
Proof.
rewrite /deriv /qderiv Frac.num_of_poly Frac.den_of_poly pderiv_one -Frac.oneE.
have -> : Frac.mul Frac.one Frac.one = Frac.one by ring.
by rewrite Frac.divE Frac.inv_one; ring.
Qed.

Lemma deriv_add x f g :
  deriv x (Frac.add f g) = Frac.add (deriv x f) (deriv x g).
Proof.
have nf := Frac.of_poly_neq0 _ (Frac.den_neq0 f).
have ng := Frac.of_poly_neq0 _ (Frac.den_neq0 g).
rewrite Frac.addE deriv_make;
  last exact: PolyGcd.mul_neq0 (Frac.den_neq0 f) (Frac.den_neq0 g).
rewrite /deriv /qderiv pderiv_add !pderiv_mul.
rewrite !Frac.of_poly_add !Frac.of_poly_mul.
move: nf ng; move: (Frac.of_poly (Frac.num f)) (Frac.of_poly (Frac.den f)).
move: (Frac.of_poly (Frac.num g)) (Frac.of_poly (Frac.den g)).
move: (pderiv x (Frac.num f)) (pderiv x (Frac.den f)).
move: (pderiv x (Frac.num g)) (pderiv x (Frac.den g)).
by move=> *; field.
Qed.

Lemma deriv_mul x f g :
  deriv x (Frac.mul f g) =
  Frac.add (Frac.mul (deriv x f) g) (Frac.mul f (deriv x g)).
Proof.
have nf := Frac.of_poly_neq0 _ (Frac.den_neq0 f).
have ng := Frac.of_poly_neq0 _ (Frac.den_neq0 g).
rewrite {1}Frac.mulE deriv_make;
  last exact: PolyGcd.mul_neq0 (Frac.den_neq0 f) (Frac.den_neq0 g).
have Ef := eq_sym (Frac.make_num_den f); rewrite Frac.make_div in Ef.
have Eg := eq_sym (Frac.make_num_den g); rewrite Frac.make_div in Eg.
rewrite /deriv /qderiv !pderiv_mul !Frac.of_poly_mul.
move: nf ng Ef Eg.
move: (Frac.of_poly (Frac.num f)) (Frac.of_poly (Frac.den f)).
move: (Frac.of_poly (Frac.num g)) (Frac.of_poly (Frac.den g)).
move: (pderiv x (Frac.num f)) (pderiv x (Frac.den f)).
move: (pderiv x (Frac.num g)) (pderiv x (Frac.den g)).
by move=> ? ? ? ? ? ? ? ? ? ? -> ->; field.
Qed.

Lemma deriv_opp x f : deriv x (Frac.opp f) = Frac.opp (deriv x f).
Proof.
have nf := Frac.of_poly_neq0 _ (Frac.den_neq0 f).
rewrite /deriv /qderiv Frac.num_opp Frac.den_opp pderiv_opp Frac.of_poly_opp.
move: nf; move: (Frac.of_poly (Frac.num f)) (Frac.of_poly (Frac.den f)).
move: (pderiv x (Frac.num f)) (pderiv x (Frac.den f)).
by move=> *; field.
Qed.

Lemma deriv_zero x : deriv x Frac.zero = Frac.zero.
Proof. by rewrite {1}Frac.zeroE deriv_of_poly pderiv_zero. Qed.

Lemma deriv_one x : deriv x Frac.one = Frac.zero.
Proof. by rewrite Frac.oneE deriv_of_poly pderiv_one. Qed.

Lemma deriv_sub x f g :
  deriv x (Frac.sub f g) = Frac.sub (deriv x f) (deriv x g).
Proof. by rewrite !Frac.subE deriv_add deriv_opp. Qed.

Lemma deriv_inv x f :
  deriv x (Frac.inv f) =
  Frac.opp (Frac.div (deriv x f) (Frac.mul f f)).
Proof.
case: (decide (f = Frac.zero)) => [->|nf].
  by rewrite Frac.inv_zero deriv_zero Frac.divE; ring.
have E : deriv x (Frac.mul (Frac.inv f) f) = deriv x Frac.one
  by rewrite Frac.mul_inv_l.
rewrite deriv_mul deriv_one in E.
move: E nf; move: (deriv x (Frac.inv f)) (deriv x f) => d d' E nf.
have -> : d = Frac.mul (Frac.mul d f) (Frac.inv f) by field.
have -> : Frac.mul d f = Frac.opp (Frac.mul (Frac.inv f) d').
{ have -> : Frac.mul d f =
    Frac.sub (Frac.add (Frac.mul d f) (Frac.mul (Frac.inv f) d'))
      (Frac.mul (Frac.inv f) d') by ring.
  rewrite E. by ring. }
rewrite Frac.divE. by field.
Qed.

Lemma deriv_div x f g :
  deriv x (Frac.div f g) =
  Frac.div (Frac.sub (Frac.mul (deriv x f) g) (Frac.mul f (deriv x g)))
    (Frac.mul g g).
Proof.
case: (decide (g = Frac.zero)) => [->|ng].
  have -> : Frac.mul Frac.zero Frac.zero = Frac.zero by ring.
  rewrite !Frac.divE Frac.inv_zero deriv_zero.
  have -> : Frac.mul f Frac.zero = Frac.zero by ring.
  by rewrite deriv_zero; ring.
rewrite Frac.divE deriv_mul deriv_inv.
by rewrite !Frac.divE Frac.subE; field.
Qed.

Lemma deriv_var_eq x : deriv x (Frac.var x) = Frac.one.
Proof. by rewrite Frac.varE deriv_of_poly pderiv_var bool_decide_eq_true_2. Qed.

Lemma deriv_var_neq x y : x ≠ y → deriv x (Frac.var y) = Frac.zero.
Proof.
by move=> ne; rewrite Frac.varE deriv_of_poly pderiv_var bool_decide_eq_false_2.
Qed.

Lemma deriv_const x f : x ∉ Frac.vars f → deriv x f = Frac.zero.
Proof.
move=> xf; have nf := Frac.of_poly_neq0 _ (Frac.den_neq0 f).
rewrite /deriv /qderiv !pderiv_const.
- move: nf; move: (Frac.of_poly (Frac.num f)) (Frac.of_poly (Frac.den f)).
  by move=> *; field.
- by move=> h; apply: xf; exact: Frac.vars_den h.
- by move=> h; apply: xf; exact: Frac.vars_num h.
Qed.

Lemma all_vars_deriv (P : term → Prop) x f :
  Frac.all_vars P f → Frac.all_vars P (deriv x f).
Proof.
move=> /Frac.all_vars_iff h.
have hn : ∀ y, y ∈ Poly.vars (Frac.num f) → P y.
{ by move=> y hy; apply: h; exact: Frac.vars_num hy. }
have hd : ∀ y, y ∈ Poly.vars (Frac.den f) → P y.
{ by move=> y hy; apply: h; exact: Frac.vars_den hy. }
have op : ∀ p, (∀ y, y ∈ Poly.vars p → P y) → Frac.all_vars P p.
{ move=> p hp; apply: Frac.all_vars_of_poly => m y mp ym; apply: hp.
  by apply/Poly.elem_of_vars; exists m. }
rewrite /deriv /qderiv.
apply: Frac.all_vars_div; last by apply: Frac.all_vars_mul; apply: op.
apply: Frac.all_vars_sub; apply: Frac.all_vars_mul;
  by [apply: all_vars_pderiv|apply: op].
Qed.

Lemma vars_deriv x f y : y ∈ Frac.vars (deriv x f) → y ∈ Frac.vars f.
Proof.
have h : Frac.all_vars (λ z, z ∈ Frac.vars f) f by apply/Frac.all_vars_iff.
by move/Frac.all_vars_iff: (all_vars_deriv (x := x) h); apply.
Qed.

End Fractions.

Section Witnesses.

Context (k : term).

Definition share_wit a t : tfrac := deriv a (log_wit k t).

Definition key_wit a b t : tfrac := deriv a (deriv b (log_wit k t)).

Lemma deriv_const_exp (V : term → Prop) a e :
  V a → const_exp V e → deriv a (to_frac e) = Frac.zero.
Proof.
move=> ha he; apply: deriv_const => /elem_of_atoms_frac.
by move=> /he.
Qed.

Lemma deriv_const_group (V : term → Prop) a r :
  V a → const_group V r → deriv a (log_wit k r) = Frac.zero.
Proof.
move=> ha hr; apply: deriv_const => /log_wit_group_atoms /hr; exact.
Qed.

Lemma functional_share_wit (V : term → Prop) a :
  V a → functional V (share_wit a).
Proof.
move=> ha; split.
- by move=> t1 t2; rewrite /share_wit log_wit_TGMul deriv_add.
- move=> t e he; rewrite /share_wit log_wit_TExp deriv_mul.
  rewrite (deriv_const_exp ha he). by ring.
- by move=> r hr; exact: deriv_const_group ha hr.
Qed.

Lemma functional_key_wit (V : term → Prop) a b :
  V a → V b → functional V (key_wit a b).
Proof.
move=> ha hb; split.
- by move=> t1 t2; rewrite /key_wit log_wit_TGMul !deriv_add.
- move=> t e he; rewrite /key_wit log_wit_TExp deriv_mul.
  rewrite (deriv_const_exp hb he) Frac.mul_zero_r deriv_add deriv_zero.
  rewrite deriv_mul (deriv_const_exp ha he). by ring.
- by move=> r hr; rewrite /key_wit (deriv_const_group hb hr) deriv_zero.
Qed.

Lemma sees_share_wit a : sees (share_wit a) {[a]}.
Proof.
move=> t ht; apply: deriv_const => /log_wit_group_atoms.
by apply: ht; set_solver.
Qed.

Lemma sees_key_wit a b : sees (key_wit a b) {[a; b]}.
Proof.
move=> t ht; apply: deriv_const => /vars_deriv /log_wit_group_atoms.
by apply: ht; set_solver.
Qed.

End Witnesses.

Section Values.

Context (k : term) (Hk : negb (is_dh k)).

Lemma share_wit_TExp_base a e :
  share_wit k a (TExp k e) = deriv a (to_frac e).
Proof. by rewrite /share_wit log_wit_TExp_base. Qed.

Lemma key_wit_TExp_base a b e :
  key_wit k a b (TExp k e) = deriv a (deriv b (to_frac e)).
Proof. by rewrite /key_wit log_wit_TExp_base. Qed.

Lemma share_wit_self a :
  is_nonce a → share_wit k a (TExp k a) = Frac.one.
Proof.
by move=> na; rewrite share_wit_TExp_base to_frac_nonce // deriv_var_eq.
Qed.

Lemma share_wit_not_atom a c :
  a ∉ atoms c → share_wit k a (TExp k c) = Frac.zero.
Proof.
by move=> ac; rewrite share_wit_TExp_base deriv_const // => /elem_of_atoms_frac.
Qed.

Lemma share_wit_nonce a c :
  is_nonce c → a ≠ c → share_wit k a (TExp k c) = Frac.zero.
Proof.
move=> nc ne; apply: share_wit_not_atom.
by rewrite atoms_atom; last by case/is_nonceP: nc => ? ->.
Qed.

Lemma key_wit_key a b :
  is_nonce a → is_nonce b → a ≠ b →
  key_wit k a b (TExp (TExp k a) b) = Frac.one.
Proof.
move=> na nb ne.
rewrite /key_wit log_wit_TExp log_wit_TExp_base // !to_frac_nonce //.
rewrite deriv_mul deriv_var_eq deriv_var_neq //.
rewrite deriv_add !deriv_mul deriv_var_eq deriv_one deriv_zero.
by ring.
Qed.

Lemma key_wit_share a b c :
  is_nonce c → key_wit k a b (TExp k c) = Frac.zero.
Proof.
move=> nc; rewrite key_wit_TExp_base to_frac_nonce //.
case: (decide (b = c)) => [->|ne].
  by rewrite deriv_var_eq deriv_one.
by rewrite deriv_var_neq // deriv_zero.
Qed.

End Values.

End Derivatives.
