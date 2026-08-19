import EML

/-!
# Solution: proofs for the Palomar Challenge

Each declaration here has the same name and type as its counterpart in
`Challenge`, and discharges it from the project library `EML` (see
`EML.Framework.PaperClaims`, `EML.Framework.GFullFix`). The definitions
`EML.eml`, `EML.EMLTerm`, `EML.EMLTerm.eval?`, `EML.EMLTermℂ` and
`EML.EMLTermℂ.eval?` are imported from the library rather than restated,
and are definitionally identical to the copies in `Challenge`.
-/

namespace EML

theorem eval?_node_eq_eml
    {env : Nat → ℝ} {a b : EMLTerm} {va vb : ℝ}
    (ha : a.eval? env = some va) (hb : b.eval? env = some vb) (hvb : 0 < vb) :
    (EMLTerm.eml a b).eval? env = some (eml va vb) :=
  EMLTerm.eval?_eml_of_pos ha hb hvb

namespace Palomar

theorem claim_var (n : Nat) :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env n) := paper_claim_var n
theorem claim_one :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some 1 := paper_claim_one
theorem claim_negOne :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (-1) := paper_claim_negOne
theorem claim_two :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some 2 := paper_claim_two
theorem claim_half_const :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (1 / 2) := paper_claim_half_const
theorem claim_e_const :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.exp 1) := paper_claim_e_const

theorem claim_exp :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.exp (env 0)) := paper_claim_exp
theorem claim_log :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 →
      t.eval? env = some (Real.log (env 0)) := paper_claim_log
theorem claim_inv :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, env 0 ≠ 0 →
      t.eval? env = some (1 / env 0) := paper_claim_inv
theorem claim_half :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 / 2) := paper_claim_half
theorem claim_minus :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (-(env 0)) := paper_claim_minus
theorem claim_sqr :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 ^ 2) := paper_claim_sqr
theorem claim_sigma :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ,
      t.eval? env = some (1 / (1 + Real.exp (-(env 0)))) := paper_claim_sigma

theorem claim_sqrt_pos :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 →
      t.eval? env = some (Real.sqrt (env 0)) := paper_claim_sqrt_pos
theorem claim_sqrt_full :
    ∀ env : Nat → ℝ, 0 ≤ env 0 →
      ∃ t : EMLTerm, t.eval? env = some (Real.sqrt (env 0)) := EMLTerm.paper_claim_sqrt_full

theorem claim_sinh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.sinh (env 0)) := paper_claim_sinh
theorem claim_cosh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.cosh (env 0)) := paper_claim_cosh
theorem claim_tanh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.tanh (env 0)) := paper_claim_tanh
theorem claim_arsinh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (Real.arsinh (env 0)) := paper_claim_arsinh
theorem claim_arcosh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 1 < env 0 →
      t.eval? env = some (Real.arcosh (env 0)) := paper_claim_arcosh
theorem claim_arcosh_full :
    ∀ env : Nat → ℝ, 1 ≤ env 0 →
      ∃ t : EMLTerm, t.eval? env = some (Real.arcosh (env 0)) := EMLTerm.paper_claim_arcosh_full
theorem claim_artanh :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, -1 < env 0 → env 0 < 1 →
      t.eval? env = some (Real.artanh (env 0)) := paper_claim_artanh

theorem claim_add :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 + env 1) := paper_claim_add
theorem claim_sub :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 - env 1) := paper_claim_sub
theorem claim_mul :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some (env 0 * env 1) := paper_claim_mul
theorem claim_div :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, env 1 ≠ 0 →
      t.eval? env = some (env 0 / env 1) := paper_claim_div
theorem claim_avg :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, t.eval? env = some ((env 0 + env 1) / 2) := paper_claim_avg
theorem claim_pow :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 →
      t.eval? env = some (Real.rpow (env 0) (env 1)) := paper_claim_pow
theorem claim_logb :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, 0 < env 0 → env 0 ≠ 1 → 0 < env 1 →
      t.eval? env = some (Real.log (env 1) / Real.log (env 0)) := paper_claim_logb
theorem claim_hypot :
    ∃ t : EMLTerm, ∀ env : Nat → ℝ, ¬(env 0 = 0 ∧ env 1 = 0) →
      t.eval? env = some (Real.sqrt (env 0 ^ 2 + env 1 ^ 2)) := paper_claim_hypot
theorem claim_hypot_full :
    ∀ env : Nat → ℝ,
      ∃ t : EMLTerm,
        t.eval? env = some (Real.sqrt (env 0 ^ 2 + env 1 ^ 2)) := EMLTerm.paper_claim_hypot_full

theorem claim_pi :
    ∃ t : EMLTermℂ, ∀ env : Nat → ℂ, t.eval? env = some (Real.pi : ℂ) := paper_claim_pi
theorem claim_i :
    ∃ t : EMLTermℂ, ∀ env : Nat → ℂ, t.eval? env = some Complex.I := paper_claim_i

theorem claim_cos :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.cos x := paper_claim_cos
theorem claim_cos_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.cos x := paper_claim_cos_neg
theorem claim_cos_zero :
    ∃ t : EMLTermℂ, ∃ vc : ℂ,
      t.eval? (fun _ : Nat => (0 : ℂ)) = some vc ∧ vc.re = Real.cos 0 :=
  ⟨EMLTermℂ.one, paper_claim_cos_zero⟩

theorem claim_sin :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x → x < Real.pi →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.sin x := paper_claim_sin
theorem claim_sin_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -Real.pi < x → x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.re = Real.sin x := paper_claim_sin_neg
theorem claim_sin_zero :
    ∃ t : EMLTermℂ, ∃ vc : ℂ,
      t.eval? (fun _ : Nat => (0 : ℂ)) = some vc ∧ vc.re = Real.sin 0 :=
  ⟨zeroPubℂ, paper_claim_sin_zero⟩
theorem claim_sin_wide :
    ∀ x : ℝ, x ≠ Real.pi / 2 →
      ∃ t : EMLTermℂ, ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc ∧
        vc.re = Real.sin x := paper_claim_sin_full

theorem claim_tan :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.tan x := paper_claim_tan_narrow
theorem claim_tan_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -Real.pi / 2 < x → x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.tan x := paper_claim_tan_neg
theorem claim_tan_zero :
    ∃ t : EMLTermℂ, ∃ vc : ℂ,
      t.eval? (fun _ : Nat => (0 : ℂ)) = some vc ∧ vc.im = Real.tan 0 :=
  ⟨zeroPubℂ, paper_claim_tan_zero⟩
theorem claim_tan_full :
    ∀ x : ℝ, Real.cos x ≠ 0 →
      ∃ t : EMLTermℂ, ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc ∧
        vc.im = Real.tan x := paper_claim_tan_full

theorem claim_arctan :
    ∃ t : EMLTermℂ, ∀ x : ℝ, 0 < x → x < Real.pi →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arctan x := paper_claim_arctan_narrow
theorem claim_arctan_neg :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -Real.pi < x → x < 0 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arctan x := paper_claim_arctan_neg
theorem claim_arctan_zero :
    ∃ t : EMLTermℂ, ∃ vc : ℂ,
      t.eval? (fun _ : Nat => (0 : ℂ)) = some vc ∧ vc.im = Real.arctan 0 :=
  ⟨zeroPubℂ, paper_claim_arctan_zero⟩
theorem claim_arctan_full :
    ∀ x : ℝ,
      ∃ t : EMLTermℂ, ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc ∧
        vc.im = Real.arctan x := paper_claim_arctan_full

theorem claim_arcsin :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -1 < x → x < 1 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arcsin x := paper_claim_arcsin_open
theorem claim_arccos :
    ∃ t : EMLTermℂ, ∀ x : ℝ, -1 < x → x < 1 →
      ∃ vc : ℂ,
        t.eval? (fun n => if n = 0 then ((x : ℝ) : ℂ) else 0) = some vc
        ∧ vc.im = Real.arccos x := paper_claim_arccos_open

end Palomar
end EML
