# d-Wave Berezinskii–Kosterlitz–Thouless Order and Superfluid Stiffness in Purely Repulsive Plaquette Hubbard Models

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves twenty-two
theorems for finite-dimensional electronic lattice Hamiltonians whose **sole
two-body interaction** is a strictly positive on-site Hubbard repulsion

$$
U \sum_x n_{x\uparrow} n_{x\downarrow}, \qquad U > 0,
$$

with no attractive interactions, phonons, intersite couplings, or external
baths. All traces act directly on the finite electronic occupation Fock space
(both full grand-canonical traces and fixed-electron-number canonical sectors),
retaining every excited state.

The formalization establishes four main physical results:

**1. Electronic $d_{x^2-y^2}$ singlet pairing symmetry, equilibrium twist response, and fixed-temperature planar subextensivity.**
For creation operators defined on the ordered spin-orbital occupation basis,
the four-corner pair operator

$$
D^+ = \frac{1}{8} \sum_{j=0}^{3} (-1)^j \bigl(c^\dagger_{u_j \uparrow} c^\dagger_{u_{j+1} \downarrow} + c^\dagger_{u_{j+1} \uparrow} c^\dagger_{u_j \downarrow}\bigr),
\qquad
D^- = (D^+)^\dagger,
$$

carries charge $2$, commutes with both total spin ladder operators (spin
singlet), and transforms with the $B_1$ character ($-1$ under internal
four-fold rotation $j \mapsto j + 1 \bmod 4$ and $+1$ under reflection
$j \mapsto 1 - j \bmod 4$) of an internal $D_4$ automorphism leaving the full
electronic Hamiltonian invariant across every planar array and crystal
considered here (multiplying single square operators and cell-averaged
operators directly by $\chi_{B_1}(g)$, while exchanging orientations
covariantly on single molecular copies). Across a single periodic seam normal to coordinate axis $i$,
weighting forward and backward single-electron hops by $e^{\pm \mathrm{i}\theta/2}$
defines the Peierls-twisted partition function $Z_L(\theta)$ (where $\theta$
is the total pair angle), the free energy
$F_{L,\beta}(\theta) = -\beta^{-1} \log \mathrm{Re}\, Z_L(\theta)$, and the
normalized equilibrium helicity modulus
$\Upsilon_{L,\beta} = L^{2-s} F_{L,\beta}''(0)$ in spatial dimension $s$.
For every fixed-cell planar model and every fixed $\beta > 0$, the largest
eigenvalue $r_L$ of the normalized $d$-wave pair correlation matrix satisfies
$r_L / L^2 \to 0$ as $L \to \infty$.

**2. Two-dimensional fixed-positive-temperature $d_{x^2-y^2}$ BKT phase, high-temperature normal phase, isotropy, and ensemble equivalence.**
On $L \times L$ square tori ($L = n + 4 \to \infty$) with each edge subdivided
into $N$ sub-edges and an even number $M$ of four-site squares (or seven-site
molecules) placed at every decorated vertex, there exist sufficiently large
finite parameters $(C, N, M)$ and hopping scales $0 < g \le g_0(C, N, M)$ and
$b_{\mathrm{h}} \in (0, 1)$, all **fixed independently of $L$ before taking
$L \to \infty$**, such that with $b = \beta g^2$:

* **Low-temperature BKT phase ($1 \le b \le 2$):** A running stiffness width
  $K_L \to K \in [C, 4000 C]$ with $\eta(K) = 1 / (2\pi K)$ simultaneously
  controls two-sided algebraic bounds
  $(1 + R)^{-\eta(K_L)} / 512 \le G_L(x, y) \le (1 + R)^{-\eta(K_L)} / 3$
  (for periodic $\ell^\infty$ distance $R$, every internal copy pair, and node
  averages), full-sequence local convergence $G_L(x, y) \to G(x, y)$, a single
  direction-independent positive Euclidean asymptotic amplitude
  $G(x, y) = A \lVert x - y \rVert_2^{-\eta(K)} (1 + o(1))$ shared by all
  internal copy pairs and their average, diameter-scale finite-torus
  convergence with an explicit electronic winding and lattice effective
  resistance correction, uniform convergence of the two-axis twist free-energy
  difference and every fixed-order directional derivative to a $2\pi$-periodic
  discrete-Gaussian potential whose curvature equals the common axial
  stiffness limit,

  ```math
  \lim_{L \to \infty} F_{L,\beta}''(0)
    = \frac{1}{\beta} \frac{\sum_{j \in \mathbb{Z}} j^2 e^{-j^2 / (2K)}}{\sum_{j \in \mathbb{Z}} e^{-j^2 / (2K)}} > 0,
  ```

  and divergent subextensive pair-matrix eigenvalue growth
  $\log r_L / \log L \to 2 - \eta(K)$ ($r_L = L^{2 - \eta(K) + o(1)}$).
* **High-temperature normal phase ($0 < b \le b_{\mathrm{h}}$ for the exact same Hamiltonian):**
  $\lvert G_L(x, y) \rvert \le 96 \cdot 2^{-R}$, vanishing axial stiffness
  $F_{L,\beta}''(0) \to 0$, exponentially flat two-axis twist response
  $\lvert F_{L,\beta}(\theta_1, \theta_2) - F_{L,\beta}(0, 0) \rvert + \lvert F_{L,\beta}''(0) \rvert \le (3/4)^L$,
  and bounded pair-matrix eigenvalue $\lvert r_L \rvert \le 3072$.
* **Arbitrary canonical sequences, connected simple bipartite graph, and ensemble equivalence:**
  Canonical results hold for **every** integer sequence $k_L$ (no parity or
  rate restriction) whose density converges to $\rho \in [0.56, 0.94]$
  (four-site squares, $U \in [3/2, 3]$, $d \in [-1/10, 13/20]$,
  $\lambda \in [9/10, 11/10]$) or $\rho \in [0.90, 1.10]$ (seven-site
  molecules within $10^{-12}$ of $`(U, d, \mu, t, \alpha) = (2, 0.517, 0, 1, 0)`$).
  At $d = 0, \lambda = 1$ and exact $3/4$ filling in every box, the four-site
  model is a **connected simple bipartite graph** with equal-sign hoppings
  $\lbrace 1, g\sqrt{2/M} \rbrace$. Along the matched grand-canonical curve at
  fixed couplings and temperature, $K$ and $A$ vary continuously with density,
  and matched canonical and grand-canonical ensembles produce the **exact same**
  width $K$ and off-diagonal thermodynamic two-point kernel $W$.

**3. Off-diagonal long-range order in the full electronic two-particle density matrix and $d$-wave singlet eigenmode selection in 2D and 3D periodic crystals.**
For two separate periodic staggered crystals on $(\mathbb{Z}/L\mathbb{Z})^s$
($s \in \lbrace 2, 3 \rbrace$, $L = 4m + 2$, $V = L^s$) with fixed couplings
independent of $L$—one with 64 four-site squares per cell ($U = 2$,
$\mu_{\mathrm{chem}} = 1$, $0 < g \le 10^{-18}$, diagonal hopping $\delta$ at
the unique crossing root in $[0.6173374, 0.6173375]$) and one with two
seven-site molecules per cell ($\mu_{\mathrm{chem}} = U/2$,
$0.62 \le r^2 / (2s) \le 0.625$, $0 < \xi, \zeta \le 10^{-60}$,
$0 < g \le 10^{-1000}$)—we prove:

* At zero twist in every finite crystal box, the ground state is a **unique
  half-filled spin singlet**.
* In the full electronic two-particle density matrix (indexed over all
  unordered distinct pairs of spin orbitals), there exists an extensive
  eigenvalue ($\ge 512 c (V - 1)$ with $c = 0.00507$ in 3D and $0.01105$ in 2D
  for 64 squares; $\ge 0.00168 V$ for two molecules), and an eigenmode
  meeting this bound can be explicitly selected in the **spin-singlet $B_1$
  subspace** with strictly positive overlap with $\sum_x D_x^+$, both at low
  temperature and in the unique pure ground state (without assuming simplicity
  of the maximal eigenvalue).
* For the two-molecule crystal, pointwise subsequential limits exist along any
  even $d_i \to \infty$ with either $\beta_i \to \infty$ at any relative rate
  or $\beta_i g^2 \ge b_{\min}(s, d_i)$, and in every such limit the pair
  correlation converges to a direction-independent constant
  $q \in [0.000105, 1]$ at infinity.
* At every fixed finite box and arbitrary $g > 0$, the ground energy
  $E_L(\theta) = \min \sigma_{\mathbb{R}}(H_L(\theta))$ is real analytic at
  $\theta = 0$ with $E_L'(0) = 0$, $E_L''(0) > 0$, and
  $\lvert F_{L,\beta}''(0) - E_L''(0) \rvert \le C_L / \beta$.

**4. Uniform-in-volume $\Theta(g^2)$ equilibrium superfluid rigidity down to zero temperature.**
For both crystals in both $s = 2$ and $s = 3$, across all sufficiently large
periods $L = 4m + 2 \equiv 2 \pmod 4$ (even index $d = L/2 - 1 \ge 10^{25}$)
and arbitrary coordinate axes
and seams, we remove the upper cutoff on $\beta g^2$ and prove the uniform
two-sided band

$$
10^{-44} g^2 \le L^{2-s} F_{L,\beta}''(0) \le 10^9 g^2,
\qquad
10^{-44} g^2 \le L^{2-s} E_L''(0) \le 10^9 g^2,
$$

for every $\beta > 0$ satisfying $\beta g^2 \ge b_{\min}(s, L)$ (where
$b_{\min} = 1/200$ or $100$ in 3D and $1 + \log(1 + L/2)$ or
$10^4 (1 + \log(1 + L/2))$ in 2D). Passing to zero temperature first in each
finite box and then taking volume lower and upper limits (with arbitrary
box-dependent axes and seams) preserves both bounds in $[10^{-44} g^2, 10^9 g^2]$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) lists all twenty-two comparison targets in
the `Plaquette.Result` namespace checked by Lake Comparator.
[Challenge.lean](Challenge.lean) (998 physical lines, 55,273 bytes) imports
only pinned `Mathlib`, shares its definition preamble verbatim with
[Plaquette/Physical.lean](Plaquette/Physical.lean), and places `by sorry` only
on the twenty-two designated theorem stubs. [Solution.lean](Solution.lean)
proves all twenty-two targets from [`Plaquette/`](Plaquette/) without importing
`Challenge.lean`, contains zero `sorry` or `native_decide`, and depends solely
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`d_wave`](Challenge.lean#L975) | Canonical anticommutation relations, spin-singlet charge $2$ pairing, and internal $D_4$ ($B_1$-character) invariance of both subdivided 2D arrays for arbitrary parameters. | [Solution](Solution.lean#L17) |
| [`equilibrium`](Challenge.lean#L976) | For arbitrary fixed-cell 2D models, valid particle sectors, and $\beta > 0$: real positivity of $Z_L(\theta)$, agreement at $\theta = 0$, differentiability of $F_L(\theta)$, and genuine second derivative $F_L''(0)$. | [Solution](Solution.lean#L18) |
| [`finite_plane`](Challenge.lean#L990) | For arbitrary fixed-cell 2D models, eventually valid particle-number sequences, and every fixed $\beta > 0$: vanishing area ratio $r_L / L^2 \to 0$ of the largest $d$-wave pair-matrix eigenvalue. | [Solution](Solution.lean#L32) |
| [`canonical_bkt`](Challenge.lean#L977) | Fixed-temperature 2D BKT phase ($1 \le \beta g^2 \le 2$) and high-temperature normal phase ($0 < \beta g^2 \le b_{\mathrm{h}}$) in the subdivided four-site array for every converging electron-number sequence with $\rho \in [0.56, 0.94]$. | [Solution](Solution.lean#L19) |
| [`bipartite_bkt`](Challenge.lean#L993) | Specialization of the four-site canonical phase theorem to $d = 0, \lambda = 1$ at exact $3/4$ filling: proves the hopping graph is connected, simple, and bipartite with equal-sign hoppings $\lbrace 1, g\sqrt{2/M} \rbrace$. | [Solution](Solution.lean#L35) |
| [`grand_bkt`](Challenge.lean#L978) | Grand-canonical four-site array with explicit cubic crossing roots $X \in [3, 6], Y \in [2, 4]$ and $\mu = (X - Y)/2 + \delta g^2$ ($\lvert \delta \rvert \le 12$): full BKT and high-temperature phases. | [Solution](Solution.lean#L20) |
| [`chemical_equivalence`](Challenge.lean#L986) | Four-site equation of state on $\gamma \in [-0.4, 0.4]$, continuous strictly increasing $\rho(\gamma)$ covering $[0.56, 0.94]$, uniform convergence in $\gamma$, continuous $K(\rho)$ and $A(\rho)$, $\lvert K - K_0 \rvert \le K_0^{-1}$, and exact canonical–grand-canonical equality of $K$ and $W$. | [Solution](Solution.lean#L28) |
| [`molecular_bkt`](Challenge.lean#L979) | Grand-canonical seven-site molecular array within $10^{-12}$ of $(2, 0.517, 0, 1, 0)$ and shift $\lvert \nu \rvert \le 11$: full BKT and high-temperature normal phases. | [Solution](Solution.lean#L21) |
| [`molecular_canonical`](Challenge.lean#L988) | Canonical seven-site molecular array for every electron-number sequence with limiting density $\rho \in [0.90, 1.10]$. | [Solution](Solution.lean#L30) |
| [`molecular_equivalence`](Challenge.lean#L989) | Seven-site equation of state covering $[0.90, 1.10]$, continuous $K$ and $A$, $\lvert K - K_0 \rvert \le K_0^{-1}$, uniform convergence in $\gamma$, and exact canonical–grand-canonical match of $K$ and $W$. | [Solution](Solution.lean#L31) |
| [`crystal_wave`](Challenge.lean#L987) | Internal $D_4$ ($B_1$-character) invariance of both the $M$-square (arbitrary $M$) and two-molecule staggered crystals in any dimension and period. | [Solution](Solution.lean#L29) |
| [`finite_crystal`](Challenge.lean#L982) | Exact half-filling ($4 \cdot 64 V$) and strict positive-temperature twist response (`StrictResponse`: real positivity, $4\pi$-periodicity, strict minimum at $0$, finite-difference bound, $F''(0) > 0$) for the 64-square crystal. | [Solution](Solution.lean#L24) |
| [`cubic_order`](Challenge.lean#L980) | 3D 64-square crystal: unique crossing root $\delta$, all-distance correlation $\ge 0.00507$, extensive 2-RDM eigenvalue $\ge 512(V - 1) \cdot 0.00507$, finite-box stiffness $> 10^{-8} g^2$, and thermodynamic $\liminf \ge 10^{-8} g^2$ at fixed $\beta g^2 \ge 1/200$. | [Solution](Solution.lean#L22) |
| [`planar_order`](Challenge.lean#L981) | 2D 64-square crystal: path-distance correlation $\ge 0.01105$, extensive 2-RDM eigenvalue $\ge 512(V - 1) \cdot 0.01105$ for $\beta g^2 \ge 1 + \log(1 + L/2)$, zero-temperature-first correlation $\liminf > 0.011$, and stiffness $> 10^{-8} g^2$ on $\max(10^6, 1 + \log(1 + L/2)) \le \beta g^2 \le V$. | [Solution](Solution.lean#L23) |
| [`condensation`](Challenge.lean#L983) | 2D and 3D two-molecule crystal ($L/2 - 1 \ge 10^{24}$, $\beta g^2 \ge b_{\min}$): mean pair correlation $\ge 0.000105$ for both orientations and their average, and extensive 2-RDM eigenvalue $\ge 0.00168 V$. | [Solution](Solution.lean#L25) |
| [`long_range`](Challenge.lean#L984) | 2D and 3D two-molecule crystal: existence of pointwise subsequential limits and direction-independent positive asymptotics $q \in [0.000105, 1]$ for all subsequential limits along arbitrary $\beta_i \to \infty$ or $\beta_i g^2 \ge b_{\min}(s, d_i)$. | [Solution](Solution.lean#L26) |
| [`rigidity`](Challenge.lean#L985) | 2D and 3D two-molecule crystal ($L/2 - 1 \ge 10^{24}$, $\max(10^{28}, b_{\min}) \le \beta g^2 \le V / 10^{20}$): real positivity of $Z(\theta)$ and explicit stiffness lower bound $L^{2-s} F''(0) \ge \kappa g^2$ on every axis and seam. | [Solution](Solution.lean#L27) |
| [`ground_state`](Challenge.lean#L991) | Uniqueness, exact half-filling, spin-singlet property, and zero-temperature expectation limit of the ground state in every finite crystal box (both 64-square and two-molecule crystals, any $g > 0$). | [Solution](Solution.lean#L33) |
| [`d_wave_modes`](Challenge.lean#L992) | Explicit selection of a macroscopic spin-singlet $B_1$ eigenmode of the full electronic 2-RDM with positive $D^+$-sum overlap, both at low positive temperatures and in the pure ground state, in both 2D and 3D crystals. | [Solution](Solution.lean#L34) |
| [`ground_curvature`](Challenge.lean#L994) | Fixed-volume real analyticity at $\theta = 0$ of $E_L(\theta) = \min \sigma_{\mathbb{R}}(H_L(\theta))$ with $E_L'(0) = 0$, $E_L''(0) > 0$, and $\lvert F_{L,\beta}''(0) - E_L''(0) \rvert \le C_L / \beta$ for every axis, seam, and $g > 0$ in both crystals. | [Solution](Solution.lean#L36) |
| [`square_rigidity`](Challenge.lean#L995) | 2D and 3D 64-square crystal ($L/2 - 1 \ge 10^{25}$): uniform-in-volume $\Theta(g^2)$ stiffness band $[10^{-44} g^2, 10^9 g^2]$ without upper $\beta$-cutoff, down to $E_L''(0)$ and through volume $\liminf / \limsup$. | [Solution](Solution.lean#L37) |
| [`molecular_rigidity`](Challenge.lean#L996) | 2D and 3D two-molecule crystal ($L/2 - 1 \ge 10^{25}$): uniform-in-volume $\Theta(g^2)$ stiffness band $[10^{-44} g^2, 10^9 g^2]$ without upper $\beta$-cutoff, down to $E_L''(0)$ and through volume $\liminf / \limsup$. | [Solution](Solution.lean#L38) |

## Reading the specification

All twenty-two theorems are formulated directly from finite-dimensional
matrix exponentials and traces in [Challenge.lean](Challenge.lean), with zero
external statistical-mechanics axioms.

| Component in `Challenge.lean` | Meaning |
| --- | --- |
| [Torus geometry and Fock algebra](Challenge.lean#L16) | `side n = n + 4`, `Site n`, `Fock ι`, `create`, `number`, `block`, `hop`, `Z`, `thermal`, `singlet`, and `D` define the occupation-basis fermionic operators, fixed-number sectors, and $d_{x^2-y^2}$ singlet pair operator. |
| [Subdivided four-site and seven-site planar arrays](Challenge.lean#L94) | `Square.model` and `Molecule.model` construct the periodic decorated unit cells (`4M(2N - 1)` and `7M(2N - 1)` sites), `phaseZ`, `free`, `stiffness`, `Wake.price`, and `Seven.Region`. |
| [Spin-wave profile, pair-matrix scaling, and BKT predicates](Challenge.lean#L222) | `SpinWave.{Coupled, Identified, Decay, Wound, Network, Profile}`, `PairScale.{Scaling, Limited, Subextensive}`, `Result.{FluxAt, Macroscopic, OrderedPlane, NormalPlane, Phases, UniformPhase, ByDensity, Reservoir, MolecularReservoir}` package the 2D fixed-temperature theorems. |
| [64-square and two-molecule staggered crystals](Challenge.lean#L563) | `Local.cubic`, `Mirror.StrictResponse`, `Crystal.{plain, H, Z, squares, makePair}` and `Dimer.{h, observable, createTwo, twisted, twistZ, stiffness, Range, floorTemp}` define the 2D/3D staggered crystals and full electronic 2-RDMs. |
| [Ground state, eigenmode selection, and uniform rigidity](Challenge.lean#L862) | `GroundAt`, `Selected`, `Condensate`, `Curved`, `UniformRigidity`, `SquareRigidity`, and `MolecularRigidity` specify finite-box uniqueness, $B_1$ eigenmode selection, ground-energy analyticity, and uniform-to-zero-temperature stiffness bounds. |

## How the proof works

The formal proof spans 3,006 modules in `Solution.lean`'s import closure
(44,563 solution declarations, including 30,257 theorems and 13,202
definitions) organized into six main stages; see [docs/Proof.md](docs/Proof.md)
for a self-contained mathematical exposition and [docs/Modules.md](docs/Modules.md)
for the module map:

1. **Certified local spectroscopy and second-order exchange.**
   Exact integer and rational matrix certificates (verified inside the Lean
   kernel, with four deterministic Python generators cross-checked byte-for-byte
   by `scripts/check.py`) establish the two-fold low-energy ground doublet
   ($N_e = 2, 4$ for the four-site square; $N_e = 6, 8$ for the seven-site
   molecule), spectral gaps on the full Fock space, and second-order
   pair-hopping exchange on coupled cells (easy-plane $J > Z$ for four-site
   squares, and orientation-dependent two-branch exchange $J_\pm, Z_\pm$ with
   positive collective longitudinal and staggered costs for all-to-all
   seven-site molecular vertices).
2. **Electronic current decomposition, charge-two periodicity, and multiscale finite-sum comparison.**
   For the subdivided 2D arrays, finite differences of Peierls-twisted traces
   yield exact current expansions. Controlling odd-charge hopping histories
   recovers exponential approach to charge $2e$ periodicity, maps the partition
   ratio to pinned integer height sums, and drives a finite-range dyadic
   multiscale comparison without inverting covariances.
3. **Isotropy, finite-torus profile, canonical projection, and ensemble equivalence.**
   Comparing four-point ratios and winding-sector determinants identifies a
   single limiting width $K$ governing both the axial stiffness and the
   direction-independent Euclidean asymptotic amplitude $A$ (up to the torus
   diameter via lattice effective resistance). Complex chemical-potential
   integration and saddle-point projections extend all results to arbitrary
   converging canonical sequences and prove exact equivalence with matched
   grand-canonical ensembles.
4. **High-temperature normal phase and all-temperature subextensivity.**
   Cluster-expansion and finite-difference bounds on the electronic trace yield
   exponential correlation decay, exponentially flat two-axis twist response,
   and bounded pair-matrix eigenvalues at $0 < \beta g^2 \le b_{\mathrm{h}}$,
   while a general complex-rotation bound proves $r_L / L^2 \to 0$ for every
   fixed planar cell and $\beta > 0$.
5. **Reflection positivity, infrared bounds, unique singlet ground state, and $B_1$ eigenmode selection.**
   On the staggered 2D and 3D crystals, spatial half-box fermion reflection
   positivity yields infrared upper bounds (via intracell/intercell comparisons
   for 64 squares and five-cell variational control plus smeared-to-equal-time
   transfer for two molecules), macroscopic pair correlations, and extensive
   2-RDM eigenvalues. Spatial half-box reflection and boundary-accessible
   algebra generation also prove uniqueness, half-filling, and spin-singlet
   character of the finite-box ground state, fixed-volume analyticity and an
   independent infinitesimal-obstruction proof of $E_L''(0) > 0$, and explicit
   selection of a macroscopic spin-singlet $B_1$ eigenmode.
6. **Disjoint time-block averaging and uniform $\Theta(g^2)$ rigidity down to $T = 0$.**
   To remove the upper cutoff on $\beta g^2$ when $\beta g^2 \gg V$, the
   thermal circle is partitioned into $R = \lceil 10^{12} b / V \rceil \ge 1$
   contiguous active blocks. Trace cyclicity retains a single-block static
   signal at full $\beta$; spatial reflection positivity and iterated Cauchy
   bounds on finite multilinear generating polynomials control two- and
   four-point moments; combining the positive-semidefinite separated block form
   with spatial nonpositivity of distinct same-parity edge cross terms and
   half-cycle decompositions yields an $O(R w^2)$ variance bound (canceling
   $b \le 160 R t$); bounded angular probes extract
   $L^{2-s} F_{L,\beta}''(0) \ge 10^{-44} g^2$; and a uniform-gauge kinetic
   projection inequality ($P T P = 0$) supplies the matching upper bound
   $10^9 g^2$. Fixed-volume convergence $F_{L,\beta}''(0) \to E_L''(0)$
   transfers both bounds to $T = 0$ without needing a volume-uniform spectral
   gap.

## Scope and background

The following questions lie outside the scope of these twenty-two theorems:

* **Homogeneous square-lattice Hubbard model:** all models here are periodic
  multi-site plaquette/molecular arrays or staggered crystals whose hopping
  geometries are explicit parts of the theorem statements.
* **Critical temperature, universal jump, and zero-temperature stiffness limit:**
  we do not assert uniqueness of a critical temperature, the universal
  Nelson–Kosterlitz jump $2/\pi$, zero-temperature condensation for the
  subdivided planar arrays, or equality of the volume $\liminf$ and $\limsup$
  of crystal stiffnesses.
* **Transverse response and real-time transport:** all stiffness theorems
  concern the equilibrium second derivative of the Peierls seam free energy
  (or ground energy); we make no claim about static transverse current
  response or real-frequency / real-time transport.

Key background literature consulted for context (no external result is assumed
as a logical axiom):

* **C. N. Yang (1962)**, *Concept of Off-Diagonal Long-Range Order and the
  Quantum Phases of Liquid He and of Superconductors*, Rev. Mod. Phys. **34**,
  694–704 ([DOI](https://doi.org/10.1103/RevModPhys.34.694)).
* **W. Kohn and J. M. Luttinger (1965)**, *New Mechanism for
  Superconductivity*, Phys. Rev. Lett. **15**, 524–526
  ([DOI](https://doi.org/10.1103/PhysRevLett.15.524)).
* **N. D. Mermin and H. Wagner (1966)**, *Absence of Ferromagnetism or
  Antiferromagnetism in One- or Two-Dimensional Isotropic Heisenberg Models*,
  Phys. Rev. Lett. **17**, 1133–1136
  ([DOI](https://doi.org/10.1103/PhysRevLett.17.1133)).
* **P. C. Hohenberg (1967)**, *Existence of Long-Range Order in One and Two
  Dimensions*, Phys. Rev. **158**, 383–386
  ([DOI](https://doi.org/10.1103/PhysRev.158.383)).
* **V. L. Berezinskii (1972)**, *Destruction of Long-Range Order in
  One-Dimensional and Two-Dimensional Systems Possessing a Continuous Symmetry
  Group. II. Quantum Systems*, Sov. Phys. JETP **34**, 610–616.
* **J. M. Kosterlitz and D. J. Thouless (1973)**, *Ordering, metastability and
  phase transitions in two-dimensional systems*, J. Phys. C **6**, 1181–1203
  ([DOI](https://doi.org/10.1088/0022-3719/6/7/010)).
* **M. E. Fisher, M. N. Barber, and D. Jasnow (1973)**, *Helicity Modulus,
  Superfluidity, and Scaling in Isotropic Systems*, Phys. Rev. A **8**,
  1111–1124 ([DOI](https://doi.org/10.1103/PhysRevA.8.1111)).
* **J. Fröhlich and T. Spencer (1981)**, *The Kosterlitz–Thouless Transition in
  Two-Dimensional Abelian Spin Systems and the Coulomb Gas*, Commun. Math. Phys.
  **81**, 527–602 ([DOI](https://doi.org/10.1007/BF01208273)).
* **E. H. Lieb (1989)**, *Two theorems on the Hubbard model*, Phys. Rev. Lett.
  **62**, 1201–1204 ([DOI](https://doi.org/10.1103/PhysRevLett.62.1201)).
* **D. J. Scalapino and S. A. Trugman (1996)**, *Local antiferromagnetic
  correlations and $`d_{x^2-y^2}`$ pairing*, Philos. Mag. B **74**, 607–610
  ([DOI](https://doi.org/10.1080/01418639608240361)).
* **H. Yao, W.-F. Tsai, and S. A. Kivelson (2007)**, *Myriad phases of the
  checkerboard Hubbard model*, Phys. Rev. B **76**, 161104(R)
  ([DOI](https://doi.org/10.1103/PhysRevB.76.161104)).
* **W.-F. Tsai, H. Yao, A. Läuchli, and S. A. Kivelson (2008)**, *Optimal
  inhomogeneity for superconductivity: Finite-size studies*, Phys. Rev. B
  **77**, 214502 ([DOI](https://doi.org/10.1103/PhysRevB.77.214502)).
* **S. Raghu, S. A. Kivelson, and D. J. Scalapino (2010)**, *Superconductivity
  in the repulsive Hubbard model: An asymptotically exact weak-coupling
  solution*, Phys. Rev. B **81**, 224505
  ([DOI](https://doi.org/10.1103/PhysRevB.81.224505)).

## Verification

Verification targets Lean 4.36.0 and pinned Mathlib v4.36.0 as specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
Offline manifest, metadata, source-integrity, invariant non-comment Lean
SHA-256, and exact generator checks require only Python 3:

```sh
python3 -B scripts/check.py --manifest
```

Full clean verification and dual-kernel Lake Comparator replay on an `x86_64`
Linux host with the pinned Mathlib cache, `bubblewrap`, and Palomar's `con-ron`
installed:

```sh
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0
VERIFY_JOBS=3 ./scripts/verify.sh
./scripts/compare.sh
```

In the recorded Linux run ([docs/Verification.md](docs/Verification.md)),
`scripts/verify.sh` (`VERIFY_JOBS=24`) rebuilt all 3,008 modules cleanly in
`14m29.06s`, checked all four exact Python generator outputs, confirmed all 22
target axiom sets against [reference/axioms.out](reference/axioms.out), and
audited all 44,563 solution declarations via
[scripts/Inventory.lean](scripts/Inventory.lean). `scripts/compare.sh` ran Lake
Comparator with `con-ron --jobs=2 --verified` (accepting **100,854** exported
declarations) and Lean's default kernel on the identical export (`47m20.48s`
total), ending with `Your solution is okay!`.

## Provenance and licensing

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex (`GPT-6.3 Astra`)
implemented the Lean proofs, rational certificates, and verification harness.
These checks constitute a local self-assessment rather than hosted Palomar
execution or independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), Palomar v0.4
metadata in [formalization.yaml](formalization.yaml), and a manual preflight
workflow in
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml).
