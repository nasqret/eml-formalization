import EML.Core
import EML.Framework.Complex.Partial

/-!
# Complex EML term language

`EMLTermℂ` is the complex-valued analogue of `EMLTerm`. The grammar is
the same — `one`, `var`, `eml` — but evaluation lands in `Option ℂ`
with a partial `eml` rule:

```
eml(a, b).eval? env = if b.eval? env = some vb ≠ 0
                      then some (Complex.exp(a.eval) − Complex.log vb)
                      else none
```

Same forward-only spec convention as the real layer (see
`Framework/EMLPartial.lean`).
-/

namespace EML

@[simp] lemma EMLTermℂ.eval?_one (env : Nat → ℂ) :
    (EMLTermℂ.one).eval? env = some 1 := rfl

@[simp] lemma EMLTermℂ.eval?_var (env : Nat → ℂ) (n : Nat) :
    (EMLTermℂ.var n).eval? env = some (env n) := rfl

/-- Constructive `eml` rule: when both children evaluate and the
second is non-zero, the partial eval gives the expected value. -/
lemma EMLTermℂ.eval?_eml_of_ne
    {env : Nat → ℂ} {a b : EMLTermℂ} {va vb : ℂ}
    (ha : a.eval? env = some va) (hb : b.eval? env = some vb)
    (hvb : vb ≠ 0) :
    (EMLTermℂ.eml a b).eval? env = some (Complex.exp va - Complex.log vb) := by
  unfold EMLTermℂ.eval?
  rw [ha, hb]
  simp [hvb]

end EML
