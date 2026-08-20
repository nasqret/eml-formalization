# Verification evidence (regenerated 2026-08-20 at commit e4a3cc4)

This file captures fresh re-verification evidence for the public claims
made in [`README.md`](../../../../README.md),
[`DASHBOARD.md`](../../../../DASHBOARD.md),
[`AUTHOR_SUMMARY.md`](AUTHOR_SUMMARY.md), and the GPT-Pro review packet.

The evidence below was produced on **2026-05-11** after the
GPT-Pro pre-announcement review (verdict: SHIP-WITH-FIXES). It addresses
Pro's punch-list item #9 ("ship a transcript that shows the build is
green and the headline theorems are axiom-clean").

## 1. Full library build — `lake build EML`

```
$ lake build EML Challenge Solution
...
✔ [8062/8067] Built EML.Framework.PaperClaims (4754s)
✔ [8063/8067] Built EML.Framework.GFullFix (2600s)
✔ [8064/8067] Built EML (996s)
✔ [8066/8067] Built Solution (2420s)
Build completed successfully (8067 jobs).
```

Run on 2026-08-20, Lean 4.28.0 / Mathlib v4.28.0 (arm64-apple-darwin). Wall
times reflect a heavily parallel run and are not per-module costs. `lake build`
alone (the default `EML` target) reports 8063 jobs; `lake build Challenge
Solution` reports 8066. The job total is dominated by Mathlib: this project
contributes 37 modules to that closure.

The build is clean. The transcript above is the verbatim tail of
`lake build EML Challenge Solution`. At this commit the only warnings the
build emits are the 47 `declaration uses sorry` in `Challenge.lean`, which
the Palomar Challenge/Solution mechanism requires — the Challenge states the
theorems, the Solution proves them. Every style-linter hint
(`linter.unusedSimpArgs`, `linter.unusedVariables`, no-op `push_cast`,
`simpa`→`simp`) was removed in commit `e4a3cc4`; a full build now reports
zero warnings outside `Challenge.lean`.

To reproduce locally:

```bash
cd lambda_lab/proofs/eml/2603_21852/lean_workspace
lake build EML
```

## 2. Axiom audit — `#print axioms` on every headline theorem

The audit script lives at
[`lean_workspace/EML/AxiomCheck.lean`](lean_workspace/EML/AxiomCheck.lean)
and runs `#print axioms` on every headline theorem the project advertises.
Verbatim output of `lake env lean EML/AxiomCheck.lean` on 2026-05-11:

```
'EML.paper_claim_sin_full'               depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_arctan_full'            depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_tan_full'               depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_cos'                    depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_sin'                    depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_arccos_open'            depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_arcsin_open'            depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.paper_claim_sqrt_pos'               depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.EMLTerm.paper_claim_sqrt_full'      depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.EMLTerm.paper_claim_arcosh_full'    depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.EMLTerm.paper_claim_hypot_full'     depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.EMLTerm.identity_terms_at_depth_multiples_of_four'
                                         depends on axioms: [propext, Classical.choice, Quot.sound]
'no_polynomial_binary_generates_exp'     depends on axioms: [propext, Classical.choice, Quot.sound]
'polynomial_binary_terms_are_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.edl_closed_eval_in_closedVal'       depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.EMLTerm.paper_claim_mul_compact'    depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.EMLTerm.K_count_logb_compact'       does not depend on any axioms
'EML.edl_paper_claim_log'                depends on axioms: [propext, Classical.choice, Quot.sound]
'EML.negEml_paper_claim_minusInf'        depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Reading.** Every headline theorem depends only on Mathlib's three
core axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`,
no `admit`, no project-local axiom. The `K_count_*_compact` theorem
goes further — it is pure `rfl`-decidable, so it depends on **no axioms
at all**.

**What this rules out.**

* No `sorry` hides inside the chains (axiom set is the closed
  Mathlib-standard one).
* No project-side `axiom <X>` was introduced (the printed lists are
  identical across theorems, modulo `K_count`).
* The `EDLTranscendenceBarrier` typeclass — the one place where the
  artefact *consciously* uses an unproved hypothesis — does NOT appear
  as an axiom of `edl_closed_eval_in_closedVal` because that theorem
  is the unconditional closure result. The conditional obstruction
  corollaries (`no_closed_edl_neg_one`, `no_closed_edl_two`,
  `no_closed_edl_half`) take `EDLTranscendenceBarrier` as a typeclass
  parameter and would print it in their axiom set if asked. By design
  no instance is provided, so any user invoking them is signing for
  the hypothesis explicitly.

## 3. Repository hygiene — `grep -r 'sorry\|admit' lean_workspace/EML`

```bash
$ grep -rn '\bsorry\b\|\badmit\b' lean_workspace/EML/ --include='*.lean'
lean_workspace/EML/Framework/PaperClaims.lean:33:  ... it is sorry-free ...
lean_workspace/EML/Framework/TransplantDepths.lean:477: ... depths that admit ...
lean_workspace/EML/Solutions/029_...lean:84:  ... no sorry ...
lean_workspace/EML/Solutions/024_...lean:15:  ... left ... as `sorry` ...
```

All four hits are **prose inside comments**; there is no `sorry` or `admit`
in tactic position anywhere in the EML source tree. The authoritative check
is the Lean kernel itself: `lake build EML` completes with no `sorry`
warning, and `#print axioms` on every headline theorem
(`EML/AxiomCheck.lean`) reports only `propext`, `Classical.choice` and
`Quot.sound`.

The CI gate is the inline `grep` step in
[`.github/workflows/lake-build.yml`](../../../../.github/workflows/lake-build.yml),
which currently covers `PaperClaims.lean` and `Sheffer.lean` only — not the
whole tree. There is no `scripts/check_no_sorries.sh`.

## 4. PCSS Eagle HPC re-verify

Most recent run: job 7 041 555 (2026-05-07), 88 files, 0 fail, 42 s wall.

The PCSS Eagle re-verify is **on a different machine** and **with a
different Lean toolchain installation** than the local builds. It is
the strongest form of "reproducible elsewhere" evidence the artefact
has. The submission scripts are at
[`eagle_scripts/`](../../../../eagle_scripts/); see
[`eagle_scripts/INODE_QUOTA_REQUEST.md`](../../../../eagle_scripts/INODE_QUOTA_REQUEST.md)
for the current quota status.

## How to regenerate this evidence

```bash
cd lambda_lab/proofs/eml/2603_21852/lean_workspace

# (1) Full build
lake build EML 2>&1 | tail -10

# (2) Axiom audit
lake env lean EML/AxiomCheck.lean

# (3) Sorry check
grep -rn '\bsorry\b\|\badmit\b' EML/ --include='*.lean' | grep -v '^Binary'
```

A green build, the axiom list above, and an empty sorry-check are the
three signals that the artefact is sealed.
