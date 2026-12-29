# Module Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This repository contains **3,010** Lean 4.36.0 files (`236,484` physical lines,
`47,544,242` bytes of Lean source, all starting with `module`, longest file
`Challenge.lean` at `998` lines):

* `1` independent problem specification ([`Challenge.lean`](../Challenge.lean)),
* `1` public solution entry point ([`Solution.lean`](../Solution.lean)),
* `1` axiom verification script ([`Axioms.lean`](../Axioms.lean)),
* `1` full-inventory declaration auditor ([`scripts/Inventory.lean`](../scripts/Inventory.lean)), and
* `3,006` proof modules under [`Plaquette/`](../Plaquette/), **every one** in the
  transitive import closure of `Solution.lean` (zero unused proof modules).

## Top-level entry points and target bridges

[`Solution.lean`](../Solution.lean) directly imports nine bridge modules under
`Plaquette/` that assemble all twenty-two comparison targets in
[`comparator.json`](../comparator.json):

| Bridge module imported by `Solution.lean` | Closure size (`Plaquette.*`) | Targets discharged |
| --- | ---: | --- |
| [`Plaquette/IrisBridge.lean`](../Plaquette/IrisBridge.lean) | 56 | `d_wave` |
| [`Plaquette/CrystalBridge.lean`](../Plaquette/CrystalBridge.lean) | 423 | `cubic_order`, `planar_order`, `finite_crystal` |
| [`Plaquette/PetalLaw.lean`](../Plaquette/PetalLaw.lean) | 1,508 | `crystal_wave` |
| [`Plaquette/RingBridge.lean`](../Plaquette/RingBridge.lean) | 2,123 | `chemical_equivalence` |
| [`Plaquette/PlaneBridge.lean`](../Plaquette/PlaneBridge.lean) | 2,270 | `equilibrium`, `canonical_bkt`, `grand_bkt`, `molecular_bkt`, `finite_plane`, `bipartite_bkt` |
| [`Plaquette/MolRingBridge.lean`](../Plaquette/MolRingBridge.lean) | 2,294 | `molecular_canonical`, `molecular_equivalence` |
| [`Plaquette/DimerBridge.lean`](../Plaquette/DimerBridge.lean) | 2,649 | `condensation`, `long_range`, `rigidity` |
| [`Plaquette/AshReport.lean`](../Plaquette/AshReport.lean) | 2,712 | `ground_state`, `d_wave_modes` |
| [`Plaquette/UniformReport.lean`](../Plaquette/UniformReport.lean) | 2,946 | `ground_curvature`, `square_rigidity`, `molecular_rigidity` |

## Thematic map of `Plaquette/`

Because the `3,006` modules in `Plaquette/` are organized into modular small
files (median `< 80` lines) to keep Lean and `con-ron` memory bounded, the
table below maps the major proof stages to their principal module families and
key terminal reports:

| Proof stage | Key module prefixes and landmark files | Role |
| --- | --- | --- |
| **Independent physical definitions** | [`Physical.lean`](../Plaquette/Physical.lean) | Verbatim copy of the definition prefix of `Challenge.lean` (compiled independently of `Challenge.lean`). |
| **Internal $D_4$ ($B_1$) symmetries** | `Iris*` (15), `Petal*` ([`IrisBridge.lean`](../Plaquette/IrisBridge.lean), [`PetalLaw.lean`](../Plaquette/PetalLaw.lean)) | Canonical anticommutation relations, spin-singlet $D^+$, and internal $B_1$ automorphisms of all four models. |
| **Four-site local certificates and exchange** | [`Tables.lean`](../Plaquette/Tables.lean), [`Checked.lean`](../Plaquette/Checked.lean), [`EData.lean`](../Plaquette/EData.lean), [`LocalGap.lean`](../Plaquette/LocalGap.lean), [`Exchange.lean`](../Plaquette/Exchange.lean), [`Roots.lean`](../Plaquette/Roots.lean) | Certified 256-state Fock spectroscopy, crossing cubics, spectral gap, and two-square easy-plane pair exchange. |
| **Seven-site local certificates and exchange** | `Seven*` (62, including `SevenData00`–`SevenData11`), `Prism*` (59, [`SevenGap.lean`](../Plaquette/SevenGap.lean), [`PrismTransfer.lean`](../Plaquette/PrismTransfer.lean)) | Certified $16,384$-state Fock spectroscopy on the seven-site molecule and inter-molecule pair exchange. |
| **Subdivided 2D arrays and vertex concentration** | `Square.lean`, `SquareProof.lean` (5 planar files in `Square*`), `Mol*` (358), `Cell*` (30), `Wire*` (17 planar; `WireRow.lean` in crystals), `Pulse*` (15), `Line*` (15) | Construction of the subdivided 4-site and 7-site 2D arrays, radial saddle concentration, and vertex trace comparison. |
| **Current expansion, charge $2e$ periodicity, and multiscale comparison** | `Crown*` (47), `Stem*` (26), `Jade*` (25), `Sky*` (24), `Dawn*` (23), `Loam*` (19), `Arbor*` (18), `Bell*` (14), `Delta*` (14), `Halo*` (14), `Tone*` (14), `Ferry*` (13), `Grow*` (13), `Riser*` (13), `Slope*` (13), [`PeriodTwo.lean`](../Plaquette/PeriodTwo.lean) | Exact bond-current expansion, odd-charge cutoff, pinned height bijection, finite-range dyadic multiscale comparison, and uniform two-axis twist derivatives. |
| **Isotropy, finite-torus profile, and pair-matrix eigenvalues** | `Lumen*` (32), `Wave*` (15), `PeakReport.lean`, `SlopeReport.lean`, `PhaseReport.lean`, `LaceReport.lean` | Direction-independent Euclidean amplitude $A$, finite-torus resistance/winding correction, and $L^{2-\eta(K)+o(1)}$ eigenvalue scaling. |
| **Canonical projection, bipartite graph, and ensemble equivalence** | `Rush*` (51), `Elbow*` (45), `Alcove*` (21), `RootArg`–`RootWire` (17 pressure/saddle files in `Root*`), `CloudArc`/`CloudPhase` (7 planar contour files in `Cloud*`), `TidePick` (13 planar files in `Tide*`), `Canopy*` (4 planar files), `Ring*`, `MolRing*`, [`CanonicalReport.lean`](../Plaquette/CanonicalReport.lean), [`GrandReport.lean`](../Plaquette/GrandReport.lean), [`MolecularReport.lean`](../Plaquette/MolecularReport.lean), [`FlintResult.lean`](../Plaquette/FlintResult.lean) | Contour-integral particle-number projection, strict monotonicity and continuity of the equation of state, exact canonical–grand-canonical equivalence, and the bipartite $3/4$-filling model. |
| **High-temperature normal phase and planar subextensivity** | `Wake*` (15), `WakeResult.lean`, `MolWakeResult.lean`, `BarResult.lean` | Exponential decay $\lvert G_L \rvert \le 96 \cdot 2^{-R}$, exponentially flat two-axis twist response, vanishing stiffness, bounded pair eigenvalues, and fixed-positive-temperature $r_L / L^2 \to 0$. |
| **64-square 2D/3D staggered crystal** | `Crystal*` (6), `Cut*` (26), `Cubic*`, `Planar*`, [`CrystalReport.lean`](../Plaquette/CrystalReport.lean) | Reflection positivity, uniform leakage and intracell/intercell energy comparisons, infrared bounds, 2D/3D condensation, and finite-window stiffness. |
| **Two-molecule 2D/3D staggered crystal** | `Dimer*` (47), `Optic*` (32), `Light*` (28), `Fabric*` (22), `Far*` (20), `Blur*` (18), `Watch*` (18, seam probes and stiffness), `CloudLaw`/`CloudTile` (6 spin-marginal files in `Cloud*`), `Flash*` (14), [`BlurResult.lean`](../Plaquette/BlurResult.lean), [`DimerBridge.lean`](../Plaquette/DimerBridge.lean) | Reflection positivity, uniform leakage and five-cell spin-marginal inequality, infrared bounds, finite-step mask for simultaneous $d_i, \beta_i \to \infty$, full 2-RDM condensation, and finite-window stiffness. |
| **Unique singlet ground state and $B_1$ eigenmode selection** | `Ash*` (5), `Elm*`, `Nut*`, `Fold*`, [`AshPlanes.lean`](../Plaquette/AshPlanes.lean), [`AshReport.lean`](../Plaquette/AshReport.lean) | Finite-box uniqueness, exact half-filling, spin-singlet ground state, and selection of a macroscopic $B_1$ singlet 2-RDM eigenmode. |
| **Fixed-volume analytic ground curvature** | `Birch*` (23), `Willow*` (16), [`WillowReport.lean`](../Plaquette/WillowReport.lean) | Simplicity-driven real analyticity of $E_L(\theta)$ at $\theta = 0$, $E_L''(0) > 0$, and $O(\beta^{-1})$ thermal convergence. |
| **Uniform-to-zero-temperature rigidity ($\Theta(g^2)$ lower and upper bounds)** | `Rose*` (63), `Tide*` (50 crystal rigidity files), `Canopy*` (25 crystal files), `Grove*` (24), `Frost*` (20), `Bin*` (17), `SquareBlock`/`SquareDense`/`SquareStatic`/`SquareWindow` (15 crystal rigidity files in `Square*`), `Gleam*` (14), `Rime*`, [`WillowEnvelope.lean`](../Plaquette/WillowEnvelope.lean), [`UniformReport.lean`](../Plaquette/UniformReport.lean) | Contiguous time-block averaging, Cauchy moment bounds, half-turn determinant reduction, bounded angular probes, uniform-gauge kinetic upper bound, and volume $\liminf / \limsup$ envelope. |

## Verification and certificate-generation scripts

* **Verification and certificate-generation scripts ([`scripts/`](../scripts/)):**
  * [`scripts/verify.sh`](../scripts/verify.sh) and
    [`scripts/check.py`](../scripts/check.py): single-pass clean build,
    metadata/pin/axiom/inventory check on Linux, plus offline `--manifest`
    audit without Lean.
  * [`scripts/compare.sh`](../scripts/compare.sh): dual-kernel Lake Comparator
    replay (`con-ron --jobs=2 --verified` + Lean default kernel) using a
    temporary configuration so [`comparator.json`](../comparator.json) stays
    clean for Palomar submission.
  * [`scripts/Inventory.lean`](../scripts/Inventory.lean): full-environment
    declaration and axiom traversal over all 3,007 solution modules via
    `Lake.Check.Axioms`.
  * [`scripts/frames.py`](../scripts/frames.py),
    [`scripts/eframes.py`](../scripts/eframes.py), and
    [`scripts/moments.py`](../scripts/moments.py): deterministic integer/rational
    generators checked byte-for-byte against `Plaquette/Tables.lean`,
    `Plaquette/Checked.lean`, `Plaquette/EData.lean`, and
    [`reference/moments.out`](../reference/moments.out).
  * [`scripts/seven.py`](../scripts/seven.py),
    [`scripts/prism.py`](../scripts/prism.py), and
    [`scripts/stellar.py`](../scripts/stellar.py): offline helper generators
    that produced the seven-site molecule rational witnesses (all verified
    internally by the Lean kernel with zero trust in Python).
