# EML Lean workspace

A Lean 4 + Mathlib library formalizing the constructive content of Odrzywołek,
*All elementary functions from a single binary operator*
([arXiv:2603.21852](https://arxiv.org/abs/2603.21852)).

This directory is also the **selected project** for the repository's
[Palomar](https://palomar-registry.org) submission: `Challenge.lean`,
`Solution.lean`, `comparator.json` and `formalization.yaml` live here.

## Toolchain

- Lean 4.28.0 (`lean-toolchain`)
- Mathlib v4.28.0, pinned by commit in `lake-manifest.json`

## Build

```bash
lake exe cache get              # fetch precompiled Mathlib oleans
lake build                      # builds the EML library      → 8063 jobs
lake build Challenge Solution   # builds the Palomar pair      → 8066 jobs
```

`lake build` is sorry-free. `EML/AxiomCheck.lean` runs `#print axioms` over the
headline theorems; run it with `lake env lean EML/AxiomCheck.lean`.

## Layout

| Path | Role |
|---|---|
| `EML/Core.lean` | **The five declarations the Palomar Challenge states its theorems over**: `eml`, `EMLTerm`, `EMLTerm.eval?`, `EMLTermℂ`, `EMLTermℂ.eval?`. Kept together, in this order, so they elaborate to exactly the same constants as the self-contained copy in `Challenge.lean`. See the warning in that file before touching it. |
| `EML/Basic.lean` | The `edl` and `negEml` companion operators. |
| `EML/Term.lean` | `EMLTerm.size` and the total evaluator `EMLTerm.eval`. |
| `EML/Framework/` | The library proper: partial semantics, the `F36Expr → ELExpr → EMLTerm` compiler, the `mk*` builder library, the complex fragment, and the public `paper_claim_*` scoreboard. 33 files. |
| `EML.lean` | Umbrella module; imports the 14 Framework entry points that make up the built library. |
| `Challenge.lean` | Palomar statement of record. Imports Mathlib only — no project module — and states 47 theorems. |
| `Solution.lean` | Palomar proofs: same names and types, discharged from `EML.Framework.*`. |
| `comparator.json` | The 47 compared declarations and the permitted axioms. |
| `formalization.yaml` | Palomar metadata: provenance, sources, classification, automation and review disclosure. |

## Modules deliberately outside the library

Three things in this tree are **not** reachable from `EML.lean` and are not
compiled by `lake build`. None of them is dead code left behind by accident:

| Path | Why it is outside |
|---|---|
| `EML/Solutions/` (62 files) | Archived per-chunk output from the auto-formalization pipeline, kept as evidence. Checked separately by `./verify_all_chunks.sh`, not by `lake build`. Some files contain `native_decide`, which is why they must stay out of the library. |
| `EML/Calc.lean` | The paper's Table-2 calculator-configuration ablation (six graded inductives). Supports `EML/Solutions/027` and `070`; not used by the Framework. |
| `EML/AxiomCheck.lean` | An audit script, not a library module. Run by hand. |

Everything else under `EML/` is in the build graph. If you add a module, either
import it from `EML.lean` or add it to the table above.
