# SLURM on Eagle — how this project re-verifies on HPC

PCSS Eagle is the supercomputer at the Poznań Supercomputing and Networking Center.
This project runs there under project `pl0414-02` (uid `nasqret`) as an
**independent re-verification** of the local `lake build EML` artefact, on a
different machine and with a different Lean toolchain installation than the
maintainer's laptop.

## The inode-quota wrinkle

Eagle's project quota counts **files**, not bytes. A single Lean toolchain is
~12 800 files; Mathlib's `.olean` cache is another ~25 000. That's already
twice the default ~13 540-file limit, before any project source. To work around
this, every script follows the same pattern:

1. **Toolchain lives as a single tarball** at
   `~/pl0414-02/scratch/elan_dl/lean4-v4.28.0-linux.tar.zst` (one file).
2. **The Lake `.lake/` cache lives as a single tarball** at
   `/mnt/storage_5/scratch/pl0414-02/lake_cache.tar` (one file).
3. At job start, both tarballs are extracted into the compute node's local
   `/tmp` (which has its own quota, separate from the project's).
4. The job runs against the extracted copies.
5. Nothing large is left behind on the project filesystem.

`INODE_QUOTA_REQUEST.md` is the support ticket asking PCSS to raise the
quota — useful as backup if the tarball trick ever stops working.

## The five `sbatch` scripts

| Script | Purpose | When to run |
|---|---|---|
| **`build_mathlib.sbatch`** | One-time cold build of Mathlib on Eagle. `lake exe cache get` first, then build. 24 cores, 48 GB, up to 2 h. | Only on first checkout, or after a Mathlib version bump. |
| **`rebuild_cache.sbatch`** | Refresh `lake_cache.tar` after local changes to `EML.Framework.*` modules. Extracts the existing cache, builds the changed modules, re-tars `.lake/`. | After committing Framework changes that would invalidate cached `.olean`s. |
| **`verify_all.sbatch`** | The headline job: parallel re-verify of every chunk + Framework module across 24 cores. Reports `OK / FAIL` per file with a total summary. 30 min wall. | After every notable push to confirm the artefact still verifies on Eagle. |
| **`verify_chunks.sbatch`** | Variant of `verify_all` restricted to the per-statement `chunks/` decomposition (now under `process_archive/chunks/`). | Audit-trail rerun for the historic chunk-based phase. |
| **`run_chunk.sbatch`** | Generic workhorse: extracts toolchain + cache to `/tmp`, then runs whatever you pass in `WORK_CMD`. 8 cores, 24 GB, 30 min. | Submit a single command, e.g.
`sbatch --export=ALL,WORK_CMD='lake env lean EML/.../<file>.lean' run_chunk.sbatch`. |
| **`verify_transplant_depths.sbatch`** | Focused re-verify of the post-frontier `TransplantDepths` module (added during the SI §1.5 #5 work). | After changes to depth-bound proofs. |

## Typical workflow after a local change

```bash
# 1. Make your changes locally, commit, push.
# 2. On a head node with this checkout at /mnt/storage_5/scratch/pl0414-02/lean_workspace:
sbatch eagle_scripts/rebuild_cache.sbatch   # ~30-60 min if many oleans changed
# 3. Once the cache tar refreshes:
sbatch eagle_scripts/verify_all.sbatch      # ~5 min wall on the 24-core node
# 4. Tail the output:
tail -f /mnt/storage_5/scratch/pl0414-02/verify_all.<jobid>.out
```

A green run prints something like:

```
ready:   2026-05-07T11:23:14Z
... per-file OK lines ...
verified: 88 files, 0 failures, 42 s wall
```

## Latest clean run

**Job 7 041 555** on 2026-05-07: 88 files, 0 failures, 42 s wall, on one
24-core node. The current `lake build EML` job count (8 062) is much larger
than 88 because Eagle verifies one `.lean` file per spawned process, whereas
local `lake build` counts every transitive olean dependency; the two numbers
measure different things but both signal a clean artefact.

## Pointers

- `INODE_QUOTA_REQUEST.md` — the support ticket draft (if quota needs raising).
- `VERIFICATION_EVIDENCE.md` (in the proof directory) — captures the verbatim
  Eagle output alongside the local-build transcript and the `#print axioms`
  audit.
