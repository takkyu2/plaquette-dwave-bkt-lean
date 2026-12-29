# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

This document summarizes the mathematical architecture proving all twenty-two
comparison targets in [`Challenge.lean`](../Challenge.lean) from finite
electronic occupation bases and exact Gibbs traces. Every definition, constant,
and estimate is proved internally in Lean 4.36.0 without external axioms.

## 1. Electronic occupation space, $d_{x^2-y^2}$ symmetry, and Peierls twists

Let $\iota$ be the finite set of spin orbitals $(x, j, \sigma)$, where $x$
indexes primitive unit cells on a torus, $j$ indexes internal orbitals, and
$\sigma \in \lbrace \uparrow, \downarrow \rbrace$. The basis of the electronic
Hilbert space is the set of subsets $s \subseteq \iota$. Ordering $\iota$ via
`Fintype.equivFin ι`, the creation matrix $c_i^\dagger$ adds $i \notin t$ with
fermionic Jordan–Wigner sign $(-1)^{\lvert \lbrace j \in t : o(j) < o(i) \rbrace \rvert}$.
Every Hamiltonian is a sum of on-site Hubbard repulsions
$U \sum_u n_{u\uparrow} n_{u\downarrow}$ ($U > 0$) and single-particle hopping
and potential terms; no attractive interaction, phonon, intersite interaction,
or external bath is introduced.

For any four corner sites $u_0, u_1, u_2, u_3$ ordered counterclockwise around
a square, the singlet pair operator is

$$
D^+ = \frac{1}{8} \sum_{j=0}^{3} (-1)^j \bigl(c^\dagger_{u_j \uparrow} c^\dagger_{u_{j+1} \downarrow} + c^\dagger_{u_{j+1} \uparrow} c^\dagger_{u_j \downarrow}\bigr),
\qquad
D^- = (D^+)^\dagger.
$$

[`Plaquette/IrisBridge.lean`](../Plaquette/IrisBridge.lean) (`d_wave`) and
[`Plaquette/PetalLaw.lean`](../Plaquette/PetalLaw.lean) (`crystal_wave`) verify
the canonical anticommutation relations, charge $+2$, commutation with both
total spin ladder operators $S^\pm$, and the exact internal $D_4$ ($B_1$)
automorphism acting simultaneously on all cells: four-fold rotation
$j \mapsto j + 1 \bmod 4$ multiplies $D^+$ by $-1$, and reflection
$j \mapsto 1 - j \bmod 4$ fixes $D^+$ (for the seven-site molecular cells, the
symmetry also exchanges the two molecular orientations and auxiliary sites
$a_A \leftrightarrow a_B$).

Across a single periodic seam normal to coordinate axis $i$, forward and
backward single-electron hops acquire phases $e^{\pm \mathrm{i}\theta/2}$, so
$\theta \in \mathbb{R}$ is the total pair twist angle. For any finite cell,
valid particle-number selector $k$ (either `none` for the full Fock trace or
`some m` for a fixed-electron sector), and $\beta > 0$,
[`Plaquette/PlaneBridge.lean`](../Plaquette/PlaneBridge.lean) (`equilibrium`)
proves that the complex twisted partition function $Z_L(\theta)$ is strictly
positive real for all $\theta \in \mathbb{R}$, equals the untwisted trace at
$\theta = 0$, and gives a differentiable free energy
$F_{L,\beta}(\theta) = -\beta^{-1} \log \mathrm{Re}\, Z_L(\theta)$ with a
genuine second derivative $F_{L,\beta}''(0)$ at $\theta = 0$. Using a complex
rotation bound on the planar pair correlation matrix,
`Plaquette.Result.finite_plane` proves that for every fixed planar cell and
every fixed $\beta > 0$, the largest eigenvalue $r_L$ of the normalized pair
correlation matrix satisfies $r_L / L^2 \to 0$ as $L \to \infty$.

## 2. Certified local spectroscopy and second-order pair exchange

Both the four-site square plaquette and the seven-site molecule realize purely
repulsive local pair binding via a level crossing between two adjacent even
electron-number sectors separated by $\Delta N_e = 2$:

* **Four-site square plaquette** ([`Plaquette/LocalGap.lean`](../Plaquette/LocalGap.lean),
  [`Plaquette/Exchange.lean`](../Plaquette/Exchange.lean),
  [`Plaquette/Roots.lean`](../Plaquette/Roots.lean),
  [`Plaquette/Tables.lean`](../Plaquette/Tables.lean)):
  For $U \in [3/2, 3]$ and diagonal hopping $d \in [-1/10, 13/20]$, exact
  three-dimensional invariant subspaces determine the crossing energies
  $X \in [3, 6]$ and $Y \in [2, 4]$ solving

  ```math
  (X - 2d)\bigl(X(X + U) - 4d^2\bigr) - 8(2X + U + 4d) = 0,
  \qquad
  \bigl((Y + U)Y - 12\bigr)(Y + 2U) - 4Y = 0.
  ```

  At chemical potential $\mu_* = (X - Y)/2$, the isolated 256-dimensional Fock
  space has a unique two-dimensional ground doublet spanning the $N_e = 2$ and
  $N_e = 4$ spin-singlet sectors with a uniform strictly positive spectral gap
  to all other states across all $2^8$ occupations. Second-order perturbation
  theory between two coupled squares (certified by exact rational matrix
  identities in [`Plaquette/Checked.lean`](../Plaquette/Checked.lean) and
  [`Plaquette/EData.lean`](../Plaquette/EData.lean)) produces an effective
  easy-plane pseudospin $1/2$ exchange with strictly positive transverse pair
  hopping $J > Z$ ($38 < J < 364$, $Z > 31$, $J - Z > 11/100$), where the
  projected $d_{x^2-y^2}$ pair operator $D^+$ acts directly as the pseudospin
  raising operator. At $U = 2, \mu_{\mathrm{chem}} = 1$, the unique root
  $\delta \in [0.6173374, 0.6173375]$ of
  $\delta^3 - (1 + \sqrt{2})\delta^2 - (8 + 3\sqrt{2})\delta + 4 + 3\sqrt{2} = 0$
  places the crossing exactly at particle–hole symmetry ($\mu_* = 1$).
* **Seven-site molecule** ([`Plaquette/SevenGap.lean`](../Plaquette/SevenGap.lean),
  [`Plaquette/SevenData00.lean`](../Plaquette/SevenData00.lean)–[`Plaquette/SevenData11.lean`](../Plaquette/SevenData11.lean),
  [`Plaquette/PrismTransfer.lean`](../Plaquette/PrismTransfer.lean)):
  Near $(U, d, \mu, t, \alpha) = (2, 0.517, 0, 1, 0)$ (within $\ell^\infty$
  radius $10^{-12}$), twelve rational certificate modules verify across the
  full $2^{14} = 16,384$-dimensional Fock space that at $\mu_{\mathrm{chem}} = U/2$
  the ground space is an isolated doublet in the $N_e = 6$ and $N_e = 8$
  spin-singlet sectors, with certified orientation-dependent two-branch
  exchange $J_\pm = J(1 \pm j)$ and $Z_\pm = J(v \pm w_{\mathrm{ex}})$
  ($66.5 < J < 69.7$, $0.004 < j < 0.051$, $1.10 < v < 1.25$,
  $0.01 < w_{\mathrm{ex}} < 0.11$, so $Z_\pm > J_\pm$ on individual links) on
  inter-molecule couplings through the diagonal-odd corner ports; at each
  all-to-all molecular vertex, the collective quadratic form yields ferromagnetic
  symmetric planar exchange $J$ together with positive fluctuation penalties
  proportional to $1 + v$, $1 - w_{\mathrm{ex}}$, and $1 + j$.

## 3. Two-dimensional fixed-temperature BKT phase and ensemble equivalence

To obtain a rigorous fixed-temperature BKT phase in two dimensions with all
parameters fixed prior to $L \to \infty$, each edge of the $L \times L$ torus
is subdivided into $N = r + 1$ sub-edges and each vertex of the subdivision
carries $M = 2(m + 1)$ copies partitioned into two sub-groups (`Copy m`). The
proof chains four stages:

1. **Vertex concentration and current expansion**
   ([`Plaquette/Square.lean`](../Plaquette/Square.lean),
   [`Plaquette/Molecule.lean`](../Plaquette/Molecule.lean),
   [`Plaquette/PeriodTwo.lean`](../Plaquette/PeriodTwo.lean)):
   Within each decorated vertex, large $M$ concentrates the collective
   pseudospin amplitude onto a radial saddle with strictly positive easy-plane
   stiffness, while weak inter-vertex hopping scales as $g / \sqrt{m + 1}$ (for
   squares) or $g \sqrt{N C} / M$ (for molecules). Expanding the Peierls-twisted
   electronic trace in bond currents and bounding odd-electron hopping loops via
   a local spectral-gap resolvent proves exponential suppression of odd winding
   sectors, recovering $2\pi$ charge $2e$ periodicity simultaneously at all real
   angles.
2. **Height duality and finite-range multiscale comparison**
   ([`Plaquette/PanResult.lean`](../Plaquette/PanResult.lean),
   [`Plaquette/MolPanResult.lean`](../Plaquette/MolPanResult.lean)):
   After summing over closed, zero-winding residual currents $j_{\mathrm{odd}}$
   supported on the retained short odd components, the electronic current splits
   as $J_{\mathrm{el}} = 2 u + j_{\mathrm{odd}}$ ($\mathrm{div}\, u = \delta_x - \delta_y$
   for a pair insertion), and the reduced pair current $u$ is parametrized by a
   reference current plus a rotated pinned integer height field at fixed pair
   winding. The proof executes a dyadic finite-range decomposition (without
   inverting global covariances) that tracks a single running stiffness width
   $K_L \in [C, 4000 C]$ across scales. Comparing both two-point insertions and
   winding-sector weights yields two-sided power-law bounds with exponent
   $\eta(K_L) = 1 / (2\pi K_L)$, uniform convergence of the centered two-axis
   twist free-energy difference and all fixed-order directional derivatives to
   the discrete-Gaussian potential
   $\Phi_{\beta, K}(\theta_1) + \Phi_{\beta, K}(\theta_2)$, and the
   pair-matrix eigenvalue exponent $2 - \eta(K)$.
3. **Isotropy, finite-torus diameter profile, and high-temperature phase**
   ([`Plaquette/GrandReport.lean`](../Plaquette/GrandReport.lean),
   [`Plaquette/MolecularReport.lean`](../Plaquette/MolecularReport.lean)):
   Comparing four-point determinant ratios across scales establishes full-sequence
   local convergence $G_L(x, y) \to G(x, y)$ and proves that all internal copy
   pairs and node averages share one positive, direction-independent Euclidean
   asymptotic amplitude $A \in [2^{-\eta(K)} / 512, 2^{\eta(K)} / 3]$.
   Including the electronic winding ratio $q_L \to e^{-1/(2K)}$ and the
   discrete torus effective resistance $R_{0,L}(x, y)$ recovers the exact same
   amplitude $A$ all the way to the torus diameter. For the exact same
   Hamiltonian at $0 < \beta g^2 \le b_{\mathrm{h}}$, finite-difference trace
   bounds establish exponential decay $\lvert G_L(x, y) \rvert \le 96 \cdot 2^{-R}$,
   exponentially flat two-axis twist free energy, vanishing stiffness, and
   bounded pair-matrix eigenvalues.
4. **Canonical projection, bipartite graph, and ensemble equivalence**
   ([`Plaquette/CanonicalReport.lean`](../Plaquette/CanonicalReport.lean),
   [`Plaquette/FlintResult.lean`](../Plaquette/FlintResult.lean),
   [`Plaquette/RingReport.lean`](../Plaquette/RingReport.lean),
   [`Plaquette/MolRingReport.lean`](../Plaquette/MolRingReport.lean)):
   Evaluating the canonical partition function by Fourier projection over a
   complex chemical-potential circle splits the contour into a saddle arc and
   suppressed tails controlled by a charge-variance lower bound. Because the
   thermodynamic equation of state $\rho(\gamma)$ is continuous and strictly
   increasing across $\gamma \in [-0.4, 0.4]$ (covering $[0.56, 0.94]$ for
   squares and $[0.90, 1.10]$ for molecules) with
   $\lvert K(\gamma) - K_0(\gamma) \rvert \le K_0(\gamma)^{-1}$, any integer
   sequence $k_L$ converging to $\rho(\gamma)$—with no parity restriction—matches
   the exact same width $K(\gamma)$ and limiting two-point kernel $W_\gamma$ as
   the grand-canonical ensemble. Setting $d = 0, \lambda = 1$ at exact $3/4$
   filling yields the connected simple bipartite graph theorem (`bipartite_bkt`).

## 4. Periodic 2D and 3D staggered crystals: ODLRO, singlet ground state, and $B_1$ modes

On the $s$-dimensional torus $(\mathbb{Z}/L\mathbb{Z})^s$ ($s \in \lbrace 2, 3 \rbrace$,
$L = 4m + 2$, $V = L^s$), the staggered cell sign $p_x = (-1)^{\sum_j x_j}$ and
$\pi$-flux intercell signs $s_a(x) = (-1)^{\sum_{j < a} x_j}$ render the
Hamiltonian reflection-positive across every plane bisecting bonds, after the
appropriate particle–hole / sign involution on the electronic Fock space:

* **Infrared bounds and extensive 2-RDM condensation**
  ([`Plaquette/CrystalReport.lean`](../Plaquette/CrystalReport.lean),
  [`Plaquette/CrystalBridge.lean`](../Plaquette/CrystalBridge.lean),
  [`Plaquette/DimerBridge.lean`](../Plaquette/DimerBridge.lean)):
  The local spectral gap, incident hopping bounds, and a Gibbs-state inequality
  first yield uniform local excitation-leakage estimates
  $\langle Q_i \rangle \le (200{,}000 g)^2$ (squares) and $(10{,}000{,}000 g)^2$
  (molecules), while spatial half-box reflection positivity yields Gaussian
  domination for the imaginary-time pair susceptibility. Using the leakage
  input, separate intracell and intercell energy comparisons in the 64-square
  crystal establish a $0.074 V$ intermediate moment floor and extensive 2-RDM
  condensation (`cubic_order`, `planar_order`). In the two-molecule crystal,
  the leakage input together with a five-cell local inequality on molecular
  spin-marginal observables and a trial-energy estimate bounds a time-smeared
  electronic susceptibility, and a midpoint replacement ($10^{-10}$ error) with
  controlled transfer estimates passes to equal-time correlations and extensive
  2-RDM condensation (`condensation`), while a finite-step infrared mask
  $W(z)^{k+1}$ removes the $L$-dependence of the 2D thermal threshold at fixed
  walk length $k$, proving (together with compactness and cofinite-convergence
  bounds) that every pointwise subsequential limit along simultaneous
  $d_i, \beta_i \to \infty$ (at arbitrary relative rates) converges to a common
  positive constant $q \in [0.000105, 1]$ at infinity
  ([`Plaquette/BlurResult.lean`](../Plaquette/BlurResult.lean), `long_range`).
* **Unique half-filled singlet ground state and $B_1$ eigenmode selection**
  ([`Plaquette/AshReport.lean`](../Plaquette/AshReport.lean),
  [`Plaquette/AshPlanes.lean`](../Plaquette/AshPlanes.lean)):
  In every finite box at zero twist, spatial half-box reflection positivity,
  a positive-semidefinite cone maximizer, generation of the full
  boundary-accessible matrix algebra (using $g > 0$, plus both $\xi > 0$ and
  $\zeta > 0$ for molecules), strict definiteness, and a commutant argument
  prove that the ground state is unique; strict definiteness supplies a nonzero
  coefficient on the reflected diagonal $(\varnothing, \varnothing)$ (exact
  half-filling), whence number conservation and simplicity force half-filling
  and spin-ladder commutation forces a total spin singlet (`ground_state`).
  Because the full two-particle density matrix commutes with both total spin
  $SU(2)$ and the internal $D_4$ automorphism (`crystal_wave`), projecting onto
  the spin-singlet $B_1$ invariant subspace preserves the Rayleigh quotient of
  the spatial sum $\sum_x D_x^+$ and selects an explicit macroscopic eigenmode
  in that subspace both at low temperature and in the pure ground state
  (`d_wave_modes`), without assuming simplicity of the largest eigenvalue.
* **Strict finite-volume twist response and ground-energy analyticity**
  ([`Plaquette/WillowReport.lean`](../Plaquette/WillowReport.lean)):
  For the square crystal ($M > 0$, even $d$, $g, \beta > 0$), reflection across
  two antipodal seams guarantees `StrictResponse` ($F_{L,\beta}''(0) > 0$,
  `finite_crystal`), while the two-molecule crystal has quantitative thermal
  bounds in `rigidity`. At fixed finite volume in both crystals, simplicity of
  the untwisted ground state gives real analyticity of
  $E_L(\theta) = \min \sigma_{\mathbb{R}}(H_L(\theta))$ near $\theta = 0$ by
  the implicit function theorem, with $E_L'(0) = 0$, $E_L''(0) > 0$ proved by
  an independent infinitesimal obstruction and positive quadratic cost
  argument, and $\lvert F_{L,\beta}''(0) - E_L''(0) \rvert \le C_L / \beta$
  controlled by the finite-box spectral gap (`ground_curvature`).

## 5. Uniform $\Theta(g^2)$ superfluid rigidity down to zero temperature

The finite-temperature stiffness bounds in `cubic_order`, `planar_order`, and
`rigidity` carry an upper cutoff on $b = \beta g^2$ proportional to volume $V$
because the full-circle averaging estimate deteriorates once $b \gg V$. To
establish uniform bounds all the way to $T = 0$ (`square_rigidity` and
`molecular_rigidity` in
[`Plaquette/UniformReport.lean`](../Plaquette/UniformReport.lean)), the proof
combines four ingredients:

1. **Contiguous active time blocks**
   ([`Plaquette/TideSlots.lean`](../Plaquette/TideSlots.lean),
   [`Plaquette/TideConstant.lean`](../Plaquette/TideConstant.lean)):
   For $b \ge 10^{28}$, partition the thermal circle into
   $R = \lceil 10^{12} b / V \rceil \ge 1$ contiguous concatenated active
   blocks of duration $80 m_1 u$ ($m_1 = \lceil \beta / (160 R u) \rceil$,
   scaled parameter $t = m_1 u g^2$, with $u = 1$ for squares and
   $u = 10^{20}/80$ for molecules) plus a single unused trailing interval,
   giving $6 \cdot 10^{25} \le t \le V / 10^{13}$ and $b \le 160 R t$. By
   cyclicity of the trace, each block is evaluated in the full Gibbs state at
   inverse temperature $\beta$ while its replacement error by a static field
   depends only on $t$, retaining at least $0.0007$ in the unattenuated
   normalized spatially averaged smeared source. For $b < 10^{28}$, one block
   suffices using a reflection-polarization error quadratic in the plane
   difference scale $w$ ([`Plaquette/RimeSquare.lean`](../Plaquette/RimeSquare.lean)).
2. **Finite generating polynomials and separated-block / spatial edge signs**
   ([`Plaquette/TideClock.lean`](../Plaquette/TideClock.lean),
   [`Plaquette/TidePositive.lean`](../Plaquette/TidePositive.lean)):
   Spatial reflection positivity across axis-and-seam cuts and iterated Cauchy
   estimates on finite multilinear generating polynomials in paired insertion
   labels bound normalized two- and four-point time-ordered moments by
   $e^{k^2} \prod_{i=1}^k p_i$ ($k = 2, 4$), where the plane-difference scale
   satisfies $5 \cdot 10^{14} t w^2 L^{s-2} = 1$. For the oriented area
   (two-component determinant) summed over the $R$ blocks between planes a
   half-period apart, the separated inter-block form $\mathrm{sep} = \mathrm{total} - \mathrm{same}$
   is positive semidefinite (supplying Cauchy–Schwarz and parallelogram
   inequalities); combining these with spatial nonpositivity of cross terms
   between distinct same-parity spatial edges, half-cycle decompositions, and
   two adjacent half-turn determinants (while restoring the $R$ diagonal terms)
   yields an $O(R w^2)$ total variance bound.
3. **Bounded angular probes and cancellation of $R$:**
   Using $\sin(h W)$ and $1 - \cos(h W)$ for the signed seam passage number $W$
   (in pair-charge units, $\pm 1/2$ per electron) on a finite time mesh, taking
   the continuum mesh limit at fixed $h$ and then $h \downarrow 0$ relates the
   surviving block signal to the second derivative of the twisted free energy:

   ```math
   p^2 R \le \beta F_{L,\beta}''(0) K_0 w^2,
   \qquad
   p = 4 \cdot 10^{-20},
   \qquad
   0 < K_0 \le 200.
   ```

   The factor $R$ cancels against $b \le 160 R t$, and substituting $w^2$
   produces $L^{2-s} F_{L,\beta}''(0) \ge 10^{-44} g^2$ uniformly for all
   $\beta g^2 \ge b_{\min}(s, L)$ with **no upper cutoff on $\beta$**.
4. **Uniform-gauge kinetic upper bound and passage to $T = 0$**
   ([`Plaquette/GleamSquareCost.lean`](../Plaquette/GleamSquareCost.lean),
   [`Plaquette/GleamDimer.lean`](../Plaquette/GleamDimer.lean),
   [`Plaquette/WillowEnvelope.lean`](../Plaquette/WillowEnvelope.lean)):
   A site-dependent $U(1)$ gauge transformation spreads the twist angle
   uniformly to $\theta / (2L)$ per bond; the trace-exponential tangent
   inequality gives $F_{L,\beta}''(0) \le \langle J + J^\dagger \rangle / (4L^2)$.
   Since every intercell link $T$ has vanishing compression onto the local
   low-energy subspace ($P T P = 0$), grouping $T = (1 - P)T + P T (1 - P)$ and
   applying Cauchy–Schwarz yields
   $\lvert \langle T \rangle \rvert \le 2 \lVert T \rVert \sqrt{\langle 1 - P \rangle} = O(g^2)$,
   giving $L^{2-s} F_{L,\beta}''(0) \le 10^9 g^2$. Finally, fixed-volume
   convergence $F_{L,\beta}''(0) \to E_L''(0)$ (`ground_curvature`) transfers
   both bounds to $L^{2-s} E_L''(0) \in [10^{-44} g^2, 10^9 g^2]$ without any
   volume-uniform gap, and `WillowEnvelope.two_limits` yields finite real
   $\liminf$ and $\limsup$ in the same band.
