import Mathlib

/-!
# Simp attributes

`pope_idx` collects the values of the Kronecker delta and the alternating symbol at numeral
indices (declared in `PopeTF.Basic`), and `pope_field` the rules for the derivatives of a
`PopeTF.FieldCalculus` (declared in `PopeTF.Fields`). Simp attributes must be registered in a
file of their own, before they are used.

## Main results

* `pope_idx` — the values of `PopeTF.kd` and `PopeTF.eps` at numeral indices.
* `pope_field` — rules that push the derivatives of a `PopeTF.FieldCalculus` through products
  and constants and put mixed partial derivatives in a fixed order.
-/

/-- Values of `PopeTF.kd` and `PopeTF.eps` at numeral indices. -/
register_simp_attr pope_idx

/-- Rules that push the derivatives of a `PopeTF.FieldCalculus` through products and constants
and put mixed partial derivatives in a fixed order. -/
register_simp_attr pope_field
