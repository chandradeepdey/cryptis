(** * The algebra of group terms

Entry point of the algebra behind the secrecy of Diffie-Hellman terms.
[group/span.v] defines combinations of shares, constants relative to a set
of variables, and the independence of shares; [group/functional.v] the
functionals that separate a term from the shares, starting with the
exponent of a base; [group/derivatives.v] the partial derivatives of
exponents and the witnesses they give for shares and keys. *)

From cryptis.hyper.core.group Require Export span functional derivatives.
