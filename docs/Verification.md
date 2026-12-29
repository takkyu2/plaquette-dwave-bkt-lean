# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) ·
[Verify log](../reference/verification/verify.log) ·
[Comparator log](../reference/verification/comparator.log) ·
[Resource record](../reference/verification/resources.txt) ·
[Axioms output](../reference/axioms.out) ·
[Palomar static log](../reference/verification/registry.log) ·
[Input manifest](../reference/verification/sources.sha256)

This document records the complete `x86_64` Linux verification executed on
2026-12-29 UTC directly on this exact 3,010-file Lean source tree (after
pruning four unused auxiliary files outside `Solution.lean`'s import closure),
the exact Python generator cross-checks, the source-integrity audit, and the
`PalomarSubmission` static validation on this standalone repository. These
records constitute a local self-assessment rather than hosted Palomar execution
or independent peer review.

## Observed timings and resource usage (`x86_64` Linux)

On 2026-12-29 UTC, all twenty-two comparison targets in
[`comparator.json`](../comparator.json) were re-verified from scratch on a
dedicated `x86_64` Linux host running Lean 4.36.0 and pinned Mathlib v4.36.0:

1. **Fresh single-pass build and full declaration audit (`scripts/verify.sh`):**
   Excluding the project's `.lake/build/lib/lean` artifacts from `LEAN_PATH`,
   `VERIFY_JOBS=24 ./scripts/verify.sh` (one thread per Lean worker) verified
   all four generator outputs byte-for-byte, compiled all 3,008 buildable
   modules (`Challenge`, `Solution`, and all 3,006 `Plaquette/` modules,
   longest dependency chain `615`) cleanly into a fresh temporary directory,
   checked [`Axioms.lean`](../Axioms.lean) against
   [`reference/axioms.out`](../reference/axioms.out), and audited all 44,563
   solution declarations with [`scripts/Inventory.lean`](../scripts/Inventory.lean).
2. **Dual-kernel Lake Comparator replay (`scripts/compare.sh`):**
   Using a temporary configuration adding only `con-ron --jobs=2 --verified`
   (without modifying the committed [`comparator.json`](../comparator.json)),
   Lake Comparator built and exported `Challenge` and `Solution` and replayed
   the exact same `Solution` export through both `con-ron` (`100,854` exported
   declarations accepted) and Lean 4.36.0's default kernel
   (`leanchecker --from-export`).

| Verification run | Wall clock time | Max RSS (GNU `time -v`) | Outcome |
| --- | ---: | ---: | --- |
| [`scripts/verify.sh`](../reference/verification/verify.log) (`VERIFY_JOBS=24`, fresh build) | `14m29.06s` (`869.0 s`) | `8,027,232` KiB (`~7.66 GiB`) | Exit `0`; 3,008 modules built (0 proof warnings); 44,563 declarations audited (`30,257` theorems, `13,202` definitions, `41` implementation details disjoint from logical closure) |
| [`scripts/compare.sh`](../reference/verification/comparator.log) (prebuilt dependencies) | `47m20.48s` | `1,712,256` KiB (`~1.63 GiB`) | Exit `0`; `con-ron: accepted 100854 declarations (--verified)`; `Lean default kernel accepts the solution`; `Your solution is okay!` |

Notes on measurements recorded in
[`reference/verification/resources.txt`](../reference/verification/resources.txt):

* The two runs executed sequentially on the exact 3,010-file Lean tree committed
  here (zero post-verification edits to any `.lean` file).
* GNU `time -v` reports the largest single-child maximum RSS over each timed
  command rather than a simultaneous sum across concurrent processes; hosted
  `palomar-namespace-16x32-v1` runner timings and memory peaks are not
  measured here.
* Inspection of `$LEAN_PREFIX/src/lean/lake/Lake/CLI/Check.lean` (SHA-256
  `55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b`) confirms
  that `verifyMatch` passes the identical exported `Solution` file to every
  configured external kernel (`con-ron`) and to Lean's `leanchecker --from-export`
  before checking theorem equality and permitted axioms.

## Scope of formal and independent checks

1. **Independent specification and zero proof `sorry`s.**
   [`Challenge.lean`](../Challenge.lean) (`998` physical lines, `55,273` bytes)
   imports only pinned `Mathlib` and matches the full definition prefix of
   [`Plaquette/Physical.lean`](../Plaquette/Physical.lean) verbatim. Only the
   twenty-two designated theorem stubs at the end of `Challenge.lean` use
   `by sorry`, producing the sole twenty-two compiler warnings in the entire
   project. [`Solution.lean`](../Solution.lean) and all `3,006` `Plaquette/`
   modules never import `Challenge.lean`, compile with zero warnings, and
   contain zero `sorry`, `admit`, `native_decide`, or extra axioms.
2. **Full local declaration and axiom audit.**
   [`Axioms.lean`](../Axioms.lean) confirms that all twenty-two public targets
   depend exclusively on `propext`, `Classical.choice`, and `Quot.sound`
   ([`reference/axioms.out`](../reference/axioms.out)).
   [`scripts/Inventory.lean`](../scripts/Inventory.lean) traverses all `3,007`
   solution modules (`Solution` plus all `3,006` `Plaquette.*` modules, all
   transitively imported by `Solution.lean`) via `Lake.Check.Axioms`, verifying
   all `44,563` declarations (`30,257` theorems, `13,202` definitions, `41`
   compiler-generated implementation details confirmed disjoint from the logical
   dependency closure).
3. **Four deterministic Python generator cross-checks.**
   `scripts/check.py` independently runs `scripts/frames.py tables`,
   `scripts/frames.py checked`, `scripts/eframes.py`, and `scripts/moments.py`
   (an independent 16-orbital signed-hopping check of 7 polynomial identities
   across 625 integer inputs) and confirms byte-for-byte equality with
   `Plaquette/Tables.lean`, `Plaquette/Checked.lean`, `Plaquette/EData.lean`,
   and [`reference/moments.out`](../reference/moments.out). None of these
   scripts is trusted by the Lean kernel.

## Standalone integrity fingerprints

All `3,010` `.lean` files committed in this standalone repository are 100%
byte-for-byte identical to the Linux-verified build recorded above (enforced by
`VM_NONCOMMENT_LEAN_SHA` in [`scripts/check.py`](../scripts/check.py) and
[`reference/verification/sources.sha256`](../reference/verification/sources.sha256)).
Every proof file under `Plaquette/` (`3,006` modules) lies inside
`Solution.lean`'s transitive import closure (zero unreachable proof modules).

| Item | Checked value |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`9` pinned packages) |
| Palomar `con-ron` (`v4.37.0-rc2`, Linux VM run) | SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `bwrap` (Linux VM run) | SHA-256 `edbc45ca6d36a62a20856a62a2120ca62d736b00bf05327262d5c23acd18bf0a` |
| Apache-2.0 [`LICENSE`](../LICENSE) | SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| Submission [`comparator.json`](../comparator.json) | SHA-256 `a1fc7ff58dbc9dcea0a3aaa8265e4eccc070cf6601c5f2058f64f4a6e7e2eaf0` (`22` targets, no `external_kernels`) |
| Verified `Lean SHA256` (`3,010` files) | `6eb10699b82756d21bfbf0f185e229c23fd59eb91e8474b181647195f5c33c1f` |
| Invariant non-comment `Lean SHA256` (`3,010` files) | `9ad21840b6782c90c6e85c36a742fd633bca75c25ec75b0cf0d13a7333465807` |
| Lean source inventory | `3,010` `module` files (`236,484` physical lines, `47,544,242` bytes); longest [`Challenge.lean`](../Challenge.lean) (`998` lines, `55,273` bytes; sole import `Mathlib`) |
| Standalone checkout size | Well under Palomar's `500 MiB` (`524,288,000` bytes) limit (exact file count and byte total verified by `scripts/check.py --manifest` and recorded in [`registry.log`](../reference/verification/registry.log)) |

## `PalomarSubmission` static validation

Offline static validation against
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` (including
`load_formalization_metadata`, `normalized_provenance`, live ORCID validation,
`load_comparator_config`, `repository_license_file`, `supported_toolchain`,
`manifest_packages`, and `inspect_lean_sources`) is recorded in
[`reference/verification/registry.log`](../reference/verification/registry.log).

## Reproducing the verification

To run offline integrity, metadata, non-comment Lean SHA-256, exact generator,
and manifest checks without invoking Lean:

```sh
python3 -B scripts/check.py --manifest
```

To reproduce the full clean single-pass build and dual-kernel Lake Comparator
verification on a Linux `x86_64` host with Lean 4.36.0, the pinned Mathlib
v4.36.0 cache, `bubblewrap`, and `/opt/palomar/bin/con-ron`:

```sh
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0
VERIFY_JOBS=3 ./scripts/verify.sh
./scripts/compare.sh
```
