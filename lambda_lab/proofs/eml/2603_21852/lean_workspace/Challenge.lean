import Mathlib

/-!
# All elementary functions from a single binary operator — statement of record

This module is the Palomar Challenge: the complete, self-contained statement of
what this project proves. It formalises the constructive content of

> Andrzej Odrzywołek, *All elementary functions from a single binary operator*,
> arXiv:2603.21852 (v2, 4 Apr 2026), CC BY 4.0.

## The claim

The paper exhibits a single binary operator on the reals,

  `eml x y = exp x − log y`   ("Exp Minus Log"),

and argues that, together with the constant `1`, it generates the whole standard
repertoire of a scientific calculator. Terms over this signature are binary trees
of identical nodes, so the grammar is `S → 1 | var n | eml(S, S)`.

Formalised here: for each of the paper's 36 calculator primitives there is a
*concrete syntax tree* `t` in that grammar whose evaluation equals the intended
elementary function on a stated domain. Each theorem below is one such claim.
Every proof in the accompanying Solution produces a concrete tree rather than an
abstract existence argument. For the forty claims that lead with `∃ t`, that tree
is a single fixed term; for the six witness-family claims listed below, the tree
is selected from the input.

## Semantics, and why it is partial

`log` is undefined at non-positive reals, but Mathlib's `Real.log` is total and
returns the junk value `0` there. A total evaluator would therefore let a proof
"succeed" at points where the paper's operator is undefined — e.g. it would make
`exp((1/2) · log x)` equal `1` rather than `0` at `x = 0`. To exclude this,
`EMLTerm.eval?` is `Option`-valued and returns `none` as soon as any subterm
`eml(_, b)` has `b ≤ 0`. So `t.eval? env = some v` asserts both that every `log`
in the tree is applied inside its true domain and that the value is `v`.
`EMLTermℂ.eval?` does the same on `ℂ`, returning `none` when `b = 0`.

## Two statement shapes, and one projection

Most claims have the form `∃ t, ∀ env, t.eval? env = some (f (env 0))`: one tree
works for every input in the stated domain. **Six** claims instead lead with `∀`
and are *witness families*, where the tree may depend on the input:
`claim_sqrt_full`, `claim_arcosh_full`, `claim_hypot_full`, `claim_sin_wide`,
`claim_tan_full` and `claim_arctan_full`. For the first three, no single
environment-independent tree exists at the boundary points `√0`, `arcosh 1`,
`hypot(0,0)`; the other three obtain their wider domains by range reduction,
selecting a tree per input. The quantifier order is genuinely weaker in all six
and each is stated as such.

The complex-fragment trig claims assert `vc.re = …` or `vc.im = …`: the witness
evaluates to a complex number whose real or imaginary *part* is the intended real
value. This is weaker than "the tree evaluates to the value" and follows the
paper's own real-part-bridge convention. Domains are stated exactly and are in
several cases proper subintervals of the function's natural domain.

Points in a function's natural domain that **no** claim here covers, and which are
therefore not asserted: `cos` at `x = 0` (the two `cos` claims cover `x > 0` and
`x < 0` only), and `arcsin` and `arccos` at `x = ±1` (both are proved on the open
interval `-1 < x < 1`). Note that `x = π/2` *is* covered for `sin`, by
`claim_sin`, whose domain `0 < x < π` contains it; only the wider witness-family
claim `claim_sin_wide` excludes that point.

Claims about a function at a single fixed input are deliberately omitted: at one
point a constant term satisfies such a statement, so it would carry no
information.

## Scope

Every domain hypothesis below is part of the claim. Where a primitive is sealed
only on an open subdomain of its natural domain, the hypothesis says so. No
claim here asserts novelty of the underlying mathematics; the mathematics is the
paper's, and this development is its machine-checked verification.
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

/-- On defined inputs an `eml` node evaluates to `eml` of its children's values,
tying the term algebra above to the definition of the operator. This is the
forward direction only: it does not characterise when `eval?` returns `none`. -/
theorem eval?_node_eq_eml
    {env : Nat → ℝ} {a b : EMLTerm} {va vb : ℝ}
    (ha : a.eval? env = some va) (hb : b.eval? env = some vb) (hvb : 0 < vb) :
    (EMLTerm.eml a b).eval? env = some (eml va vb) := sorry

namespace Palomar

/-! ## Atoms and constants (6 primitives) -/

/-- The `n`-th input is EML-expressible. -/
theorem claim_var (n : Nat) :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env n) := sorry

/-- The constant `1`. -/
theorem claim_one :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some 1 := sorry

/-- The constant `-1`. -/
theorem claim_negOne :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (-1) := sorry

/-- The constant `2`. -/
theorem claim_two :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some 2 := sorry

/-- The constant `1/2`. -/
theorem claim_half_const :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (1 / 2) := sorry

/-- Euler's number `e = exp 1`. -/
theorem claim_e_const :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.exp 1) := sorry

/-! ## Real unary primitives (7) -/

/-- `exp` on all of `ℝ`. -/
theorem claim_exp :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.exp (env 0)) := sorry

/-- `log` on its natural domain `x > 0`. -/
theorem claim_log :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 →
      t.eval? env = some (Real.log (env 0)) := sorry

/-- Reciprocal `1/x` on its natural domain `x ≠ 0`. -/
theorem claim_inv :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, env 0 ≠ 0 →
      t.eval? env = some (1 / env 0) := sorry

/-- Halving `x/2`, on all of `ℝ`. -/
theorem claim_half :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 / 2) := sorry

/-- Negation `-x`, on all of `ℝ`. -/
theorem claim_minus :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (-(env 0)) := sorry

/-- Squaring `x²`, on all of `ℝ`. -/
theorem claim_sqr :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 ^ 2) := sorry

/-- The logistic sigmoid `σ x = 1 / (1 + exp (-x))`, on all of `ℝ`. -/
theorem claim_sigma :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ,
      t.eval? env = some (1 / (1 + Real.exp (-(env 0)))) := sorry

/-! ## Square root (1 primitive, two shapes)

`√` is sealed by a single tree on the open ray `x > 0`. At `x = 0` no single
environment-independent tree works, so the boundary is covered separately by
`claim_sqrt_full`, whose quantifiers are in the weaker `∀ env, ∃ t` order. -/

/-- `√x` on `x > 0`, by one tree valid throughout. -/
theorem claim_sqrt_pos :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 →
      t.eval? env = some (Real.sqrt (env 0)) := sorry

/-- `√x` on all of `x ≥ 0`, including the boundary `x = 0`, as a witness
*family*: the tree may depend on the environment. -/
theorem claim_sqrt_full :
    ∀ env : Nat → ℝ, 0 ≤ env 0 →
      ∃ t : EMLTerm, t.eval? env = some (Real.sqrt (env 0)) := sorry

/-! ## Hyperbolic and inverse hyperbolic (6 primitives) -/

/-- `sinh` on all of `ℝ`. -/
theorem claim_sinh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.sinh (env 0)) := sorry

/-- `cosh` on all of `ℝ`. -/
theorem claim_cosh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.cosh (env 0)) := sorry

/-- `tanh` on all of `ℝ`. -/
theorem claim_tanh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.tanh (env 0)) := sorry

/-- `arsinh` on all of `ℝ`. -/
theorem claim_arsinh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.arsinh (env 0)) := sorry

/-- `arcosh` on the open ray `x > 1`. The boundary `x = 1` is covered by
`claim_arcosh_full`. -/
theorem claim_arcosh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 1 < env 0 →
      t.eval? env = some (Real.arcosh (env 0)) := sorry

/-- `arcosh` on all of `x ≥ 1`, including the boundary, as a witness family. -/
theorem claim_arcosh_full :
    ∀ env : Nat → ℝ, 1 ≤ env 0 →
      ∃ t : EMLTerm, t.eval? env = some (Real.arcosh (env 0)) := sorry

/-- `artanh` on its natural domain `-1 < x < 1`. -/
theorem claim_artanh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, -1 < env 0 → env 0 < 1 →
      t.eval? env = some (Real.artanh (env 0)) := sorry

/-! ## Binary primitives (8) -/

/-- Addition, on all of `ℝ²`. -/
theorem claim_add :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 + env 1) := sorry

/-- Subtraction, on all of `ℝ²`. -/
theorem claim_sub :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 - env 1) := sorry

/-- Multiplication, on all of `ℝ²`. -/
theorem claim_mul :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 * env 1) := sorry

/-- Division on its natural domain `y ≠ 0`. -/
theorem claim_div :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, env 1 ≠ 0 →
      t.eval? env = some (env 0 / env 1) := sorry

/-- Arithmetic mean, on all of `ℝ²`. -/
theorem claim_avg :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some ((env 0 + env 1) / 2) := sorry

/-- Real power `x ^ y` (Mathlib's `Real.rpow`) on the natural domain `x > 0`. -/
theorem claim_pow :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 →
      t.eval? env = some (Real.rpow (env 0) (env 1)) := sorry

/-- Logarithm to base `x` of `y`, i.e. `log y / log x`, on `x > 0`, `x ≠ 1`,
`y > 0`. -/
theorem claim_logb :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 → env 0 ≠ 1 → 0 < env 1 →
      t.eval? env = some (Real.log (env 1) / Real.log (env 0)) := sorry

/-- Euclidean norm `√(x² + y²)` away from the origin. The origin is covered by
`claim_hypot_full`. -/
theorem claim_hypot :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, ¬(env 0 = 0 ∧ env 1 = 0) →
      t.eval? env = some (Real.sqrt (env 0 ^ 2 + env 1 ^ 2)) := sorry

/-- Euclidean norm on all of `ℝ²`, including the origin, as a witness family. -/
theorem claim_hypot_full :
    ∀ env : Nat → ℝ,
      ∃ t : EMLTerm,
        t.eval? env = some (Real.sqrt (env 0 ^ 2 + env 1 ^ 2)) := sorry

/-! ## Complex constants (2 primitives)

`π` and `i` are witnessed by literal complex EML trees. This development proves
no inexpressibility statement, so nothing here asserts that they are *unreachable*
in the real fragment; the complex layer is the route taken, not a proven
necessity. -/

/-- The constant `π`, as a literal complex EML tree. -/
theorem claim_pi :
    ∃ t : EMLTermℂ, ∀ env : Nat → ℂ, t.eval? env = some (Real.pi : ℂ) := sorry

/-- The imaginary unit `i`, as a literal complex EML tree. -/
theorem claim_i :
    ∃ t : EMLTermℂ, ∀ env : Nat → ℂ, t.eval? env = some Complex.I := sorry

/-! ## Trigonometric and inverse trigonometric (6 primitives)

These are the paper's real-part / imaginary-part bridge claims. The witness is a
complex tree evaluated at the real input `x` placed in slot `0`; the assertion is
about `vc.re` or `vc.im`, not about `vc` itself. Each stated domain is exactly
what is proved, and several are proper subintervals of the natural domain. -/

/-- `cos x` for `x > 0`, via the real part of a complex witness. -/
theorem claim_cos :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.cos x := sorry

/-- `cos x` for `x < 0`, by the companion negative-side witness. -/
theorem claim_cos_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.cos x := sorry

/-- `sin x` on `0 < x < π`. -/
theorem claim_sin :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x → x < Real.pi →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.sin x := sorry

/-- `sin x` on `-π < x < 0`. -/
theorem claim_sin_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -Real.pi < x → x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.sin x := sorry

/-- `sin x` for every `x ≠ π/2`, as a witness family (the tree depends on `x`).
The excluded point is not a gap in the development: `claim_sin` above covers
`0 < x < π`, which contains `π/2`. -/
theorem claim_sin_wide :
    ∀ x : ℝ, x ≠ Real.pi / 2 →
      ∃ t : EMLTermℂ, ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc ∧
        vc.re = Real.sin x := sorry

/-- `tan x` on `0 < x < π/2`. -/
theorem claim_tan :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.tan x := sorry

/-- `tan x` on `-π/2 < x < 0`. -/
theorem claim_tan_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -Real.pi / 2 < x → x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.tan x := sorry

/-- `tan x` on its **full** natural domain `cos x ≠ 0`, as a witness family. -/
theorem claim_tan_full :
    ∀ x : ℝ, Real.cos x ≠ 0 →
      ∃ t : EMLTermℂ, ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc ∧
        vc.im = Real.tan x := sorry

/-- `arctan x` on `0 < x < π`. -/
theorem claim_arctan :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x → x < Real.pi →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arctan x := sorry

/-- `arctan x` on `-π < x < 0`. -/
theorem claim_arctan_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -Real.pi < x → x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arctan x := sorry

/-- `arctan x` on its **full** natural domain `ℝ`, as a witness family. -/
theorem claim_arctan_full :
    ∀ x : ℝ,
      ∃ t : EMLTermℂ, ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc ∧
        vc.im = Real.arctan x := sorry

/-- `arcsin x` on the open interval `-1 < x < 1`. -/
theorem claim_arcsin :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -1 < x → x < 1 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arcsin x := sorry

/-- `arccos x` on the open interval `-1 < x < 1`. -/
theorem claim_arccos :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -1 < x → x < 1 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arccos x := sorry

end Palomar

end EML
