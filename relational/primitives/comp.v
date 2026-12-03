(** Relational specs of the primitives of [cryptis/primitives/comp.v]: term
    equality and the operations on exponentials. *)

From reloc Require Import reloc.
From cryptis.core Require Import term.
From cryptis.primitives Require Import pre_term comp.
From cryptis.hyper Require Import lib.
From cryptis.hyper.proofmode Require Import classes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Proofs.

Context `{!relocG Σ}.

Implicit Types E : coPset.
Implicit Types t : term.
Implicit Types Ψ : val → val → iProp Σ.

Lemma refines_eq_term_l E K e t1 t2 Ψ :
  (REL fill K (#(bool_decide (t1 = t2)) : expr) << e @ E : Ψ) -∗
  REL fill K (eq_term t1 t2) << e @ E : Ψ.
Proof. pure_twp_rel twp_eq_term. Qed.

Lemma refines_eq_term_r E K e t1 t2 Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (#(bool_decide (t1 = t2)) : expr) @ E : Ψ) -∗
  REL e << fill K (eq_term t1 t2) @ E : Ψ.
Proof. pure_twp_rel twp_eq_term. Qed.

Lemma refines_eq_term t1 t2 t1' t2' Ψ :
  Ψ #(bool_decide (t1 = t2)) #(bool_decide (t1' = t2')) -∗
  REL (eq_term t1 t2) << (eq_term t1' t2') : Ψ.
Proof.
iIntros "HΨ".
rel_apply_l refines_eq_term_l. rel_apply_r refines_eq_term_r.
rel_values.
Qed.

Lemma refines_texp_l E K e t1 t2 Ψ :
  (REL fill K (TExp t1 t2 : expr) << e @ E : Ψ) -∗
  REL fill K (texp t1 t2) << e @ E : Ψ.
Proof. pure_twp_rel twp_texp. Qed.

Lemma refines_texp_r E K e t1 t2 Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TExp t1 t2 : expr) @ E : Ψ) -∗
  REL e << fill K (texp t1 t2) @ E : Ψ.
Proof. pure_twp_rel twp_texp. Qed.

Lemma refines_texp t1 t2 t1' t2' Ψ :
  Ψ (TExp t1 t2) (TExp t1' t2') -∗
  REL (texp t1 t2) << (texp t1' t2') : Ψ.
Proof.
iIntros "HΨ".
rel_apply_l refines_texp_l. rel_apply_r refines_texp_r.
rel_values.
Qed.

Lemma refines_tmul_l E K e t1 t2 Ψ :
  (REL fill K (TMul t1 t2 : expr) << e @ E : Ψ) -∗
  REL fill K (tmul t1 t2) << e @ E : Ψ.
Proof. pure_twp_rel twp_tmul. Qed.

Lemma refines_tmul_r E K e t1 t2 Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TMul t1 t2 : expr) @ E : Ψ) -∗
  REL e << fill K (tmul t1 t2) @ E : Ψ.
Proof. pure_twp_rel twp_tmul. Qed.

Lemma refines_tinv_l E K e t Ψ :
  (REL fill K (TInv t : expr) << e @ E : Ψ) -∗
  REL fill K (tinv t) << e @ E : Ψ.
Proof. pure_twp_rel twp_tinv. Qed.

Lemma refines_tinv_r E K e t Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TInv t : expr) @ E : Ψ) -∗
  REL e << fill K (tinv t) @ E : Ψ.
Proof. pure_twp_rel twp_tinv. Qed.

Lemma refines_tone_l E K e Ψ :
  (REL fill K (TOne : expr) << e @ E : Ψ) -∗
  REL fill K (tone #()) << e @ E : Ψ.
Proof. pure_twp_rel twp_tone. Qed.

Lemma refines_tone_r E K e Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TOne : expr) @ E : Ψ) -∗
  REL e << fill K (tone #()) @ E : Ψ.
Proof. pure_twp_rel twp_tone. Qed.

Lemma refines_tadd_l E K e t1 t2 Ψ :
  (REL fill K (TSum t1 t2 : expr) << e @ E : Ψ) -∗
  REL fill K (tadd t1 t2) << e @ E : Ψ.
Proof. pure_twp_rel twp_tadd. Qed.

Lemma refines_tadd_r E K e t1 t2 Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TSum t1 t2 : expr) @ E : Ψ) -∗
  REL e << fill K (tadd t1 t2) @ E : Ψ.
Proof. pure_twp_rel twp_tadd. Qed.

Lemma refines_topp_l E K e t Ψ :
  (REL fill K (TOpp t : expr) << e @ E : Ψ) -∗
  REL fill K (topp t) << e @ E : Ψ.
Proof. pure_twp_rel twp_topp. Qed.

Lemma refines_topp_r E K e t Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TOpp t : expr) @ E : Ψ) -∗
  REL e << fill K (topp t) @ E : Ψ.
Proof. pure_twp_rel twp_topp. Qed.

Lemma refines_tzero_l E K e Ψ :
  (REL fill K (TZero : expr) << e @ E : Ψ) -∗
  REL fill K (tzero #()) << e @ E : Ψ.
Proof. pure_twp_rel twp_tzero. Qed.

Lemma refines_tzero_r E K e Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TZero : expr) @ E : Ψ) -∗
  REL e << fill K (tzero #()) @ E : Ψ.
Proof. pure_twp_rel twp_tzero. Qed.

Lemma refines_tgmul_l E K e t1 t2 Ψ :
  (REL fill K (TGMul t1 t2 : expr) << e @ E : Ψ) -∗
  REL fill K (tgmul t1 t2) << e @ E : Ψ.
Proof. pure_twp_rel twp_tgmul. Qed.

Lemma refines_tgmul_r E K e t1 t2 Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TGMul t1 t2 : expr) @ E : Ψ) -∗
  REL e << fill K (tgmul t1 t2) @ E : Ψ.
Proof. pure_twp_rel twp_tgmul. Qed.

Lemma refines_tginv_l E K e t Ψ :
  (REL fill K (TGInv t : expr) << e @ E : Ψ) -∗
  REL fill K (tginv t) << e @ E : Ψ.
Proof. pure_twp_rel twp_tginv. Qed.

Lemma refines_tginv_r E K e t Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TGInv t : expr) @ E : Ψ) -∗
  REL e << fill K (tginv t) @ E : Ψ.
Proof. pure_twp_rel twp_tginv. Qed.

Lemma refines_tgone_l E K e Ψ :
  (REL fill K (TGOne : expr) << e @ E : Ψ) -∗
  REL fill K (tgone #()) << e @ E : Ψ.
Proof. pure_twp_rel twp_tgone. Qed.

Lemma refines_tgone_r E K e Ψ :
  ↑specN ⊆ E →
  (REL e << fill K (TGOne : expr) @ E : Ψ) -∗
  REL e << fill K (tgone #()) @ E : Ψ.
Proof. pure_twp_rel twp_tgone. Qed.

Definition rel_prim_l_eq_term (v1 v2 : val) : RelPrimL Σ (eq_term v1 v2) _ :=
  refines_eq_term_l.
Definition rel_prim_r_eq_term (v1 v2 : val) : RelPrimR Σ (eq_term v1 v2) _ :=
  refines_eq_term_r.
Definition rel_prim_l_texp (v1 v2 : val) : RelPrimL Σ (texp v1 v2) _ :=
  refines_texp_l.
Definition rel_prim_r_texp (v1 v2 : val) : RelPrimR Σ (texp v1 v2) _ :=
  refines_texp_r.
Definition rel_prim_l_tmul (v1 v2 : val) : RelPrimL Σ (tmul v1 v2) _ :=
  refines_tmul_l.
Definition rel_prim_r_tmul (v1 v2 : val) : RelPrimR Σ (tmul v1 v2) _ :=
  refines_tmul_r.
Definition rel_prim_l_tinv (v1 : val) : RelPrimL Σ (tinv v1) _ :=
  refines_tinv_l.
Definition rel_prim_r_tinv (v1 : val) : RelPrimR Σ (tinv v1) _ :=
  refines_tinv_r.
Definition rel_prim_l_tone (v1 : val) : RelPrimL Σ (tone v1) _ :=
  refines_tone_l.
Definition rel_prim_r_tone (v1 : val) : RelPrimR Σ (tone v1) _ :=
  refines_tone_r.
Definition rel_prim_l_tadd (v1 v2 : val) : RelPrimL Σ (tadd v1 v2) _ :=
  refines_tadd_l.
Definition rel_prim_r_tadd (v1 v2 : val) : RelPrimR Σ (tadd v1 v2) _ :=
  refines_tadd_r.
Definition rel_prim_l_topp (v1 : val) : RelPrimL Σ (topp v1) _ :=
  refines_topp_l.
Definition rel_prim_r_topp (v1 : val) : RelPrimR Σ (topp v1) _ :=
  refines_topp_r.
Definition rel_prim_l_tzero (v1 : val) : RelPrimL Σ (tzero v1) _ :=
  refines_tzero_l.
Definition rel_prim_r_tzero (v1 : val) : RelPrimR Σ (tzero v1) _ :=
  refines_tzero_r.
Definition rel_prim_l_tgmul (v1 v2 : val) : RelPrimL Σ (tgmul v1 v2) _ :=
  refines_tgmul_l.
Definition rel_prim_r_tgmul (v1 v2 : val) : RelPrimR Σ (tgmul v1 v2) _ :=
  refines_tgmul_r.
Definition rel_prim_l_tginv (v1 : val) : RelPrimL Σ (tginv v1) _ :=
  refines_tginv_l.
Definition rel_prim_r_tginv (v1 : val) : RelPrimR Σ (tginv v1) _ :=
  refines_tginv_r.
Definition rel_prim_l_tgone (v1 : val) : RelPrimL Σ (tgone v1) _ :=
  refines_tgone_l.
Definition rel_prim_r_tgone (v1 : val) : RelPrimR Σ (tgone v1) _ :=
  refines_tgone_r.

End Proofs.

#[global] Hint Resolve
  rel_prim_l_eq_term rel_prim_r_eq_term
  rel_prim_l_texp rel_prim_r_texp
  rel_prim_l_tmul rel_prim_r_tmul
  rel_prim_l_tinv rel_prim_r_tinv
  rel_prim_l_tone rel_prim_r_tone
  rel_prim_l_tadd rel_prim_r_tadd
  rel_prim_l_topp rel_prim_r_topp
  rel_prim_l_tzero rel_prim_r_tzero
  rel_prim_l_tgmul rel_prim_r_tgmul
  rel_prim_l_tginv rel_prim_r_tginv
  rel_prim_l_tgone rel_prim_r_tgone
  : rel_prims.
