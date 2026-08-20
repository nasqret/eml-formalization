import Mathlib

/-!
# EML core: the operator, the term grammars, and their partial semantics

This module is the single source of truth for the five declarations that the
Palomar Challenge module states its theorems over: `eml`, `EMLTerm`,
`EMLTerm.eval?`, `EMLTermℂ` and `EMLTermℂ.eval?`.

They are collected here, in this order, so that they elaborate to exactly the
same constants as the self-contained copy in `Challenge.lean`. Lean's equation
compiler reuses and numbers `match_*` auxiliaries per module, so splitting these
definitions across modules — as this development previously did — produced
constants that differed from the Challenge copy in their *values* even though
their types and pretty-printed forms were identical. Comparator compares whole
declarations, so that difference is fatal. Do not move these definitions apart,
do not reorder them, and do not insert declarations between them.
-/

namespace EML

/-! ## The operator and its term algebra -/

/-- The **EML operator** of the paper: `eml x y = exp x − log y`.
This is the single binary operation from which everything else is built. -/
noncomputable def eml (x y : ℝ) : ℝ := Real.exp x - Real.log y

/-- Abstract syntax of EML expressions over the paper's grammar
`S → 1 | var n | eml(S, S)`. `var n` denotes the `n`-th input of the
surrounding environment; `one` is the constant `1`. -/
inductive EMLTerm
  | one : EMLTerm
  | var : Nat → EMLTerm
  | eml : EMLTerm → EMLTerm → EMLTerm
  deriving Repr

/-- Partial evaluation of an EML term under an environment. Returns `none`
exactly when some subterm `eml(a, b)` has `b ≤ 0`, i.e. when the paper's
operator would apply `log` outside its domain. Otherwise returns `some` of
the term's value. -/
noncomputable def EMLTerm.eval? (env : Nat → ℝ) : EMLTerm → Option ℝ
  | .one     => some 1
  | .var n   => some (env n)
  | .eml a b =>
      match EMLTerm.eval? env a, EMLTerm.eval? env b with
      | some va, some vb =>
          if 0 < vb then some (Real.exp va - Real.log vb) else none
      | _, _ => none

/-- Abstract syntax of complex EML expressions: the same grammar, evaluated
over `ℂ`. Needed for the paper's `π`, `i` and trigonometric primitives. -/
inductive EMLTermℂ where
  | one : EMLTermℂ
  | var : Nat → EMLTermℂ
  | eml : EMLTermℂ → EMLTermℂ → EMLTermℂ
  deriving Repr

/-- Partial evaluation over `ℂ`. Returns `none` exactly when some subterm
`eml(a, b)` has `b = 0`, where the principal complex logarithm is undefined. -/
noncomputable def EMLTermℂ.eval? (env : Nat → ℂ) : EMLTermℂ → Option ℂ
  | .one     => some 1
  | .var n   => some (env n)
  | .eml a b =>
      match EMLTermℂ.eval? env a, EMLTermℂ.eval? env b with
      | some va, some vb =>
          if vb = 0 then none else some (Complex.exp va - Complex.log vb)
      | _, _ => none

end EML
