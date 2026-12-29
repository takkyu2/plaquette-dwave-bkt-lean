module

public import Plaquette.WakeDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform derivative and period of the real logarithm at an arbitrary background. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Metric
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (c : Cell P I E) {k : Option ℕ} {β : ℝ}

def ray (θ : LinkField n) (i : Bool) (t : ℝ) := θ + (t:ℂ) • seam i

theorem Pure.ray (h : Pure θ) (i : Bool) (t : ℝ) : Pure (Wake.ray θ i t) := by
  intro e
  rw [Wake.ray,Pi.add_apply,map_add,h e,imaginary_seam,neg_add]

def line (c : Cell P I E) (k : Option ℕ) (β : ℝ) (θ : LinkField n) (i : Bool) (t : ℝ) :=
  Real.log (zRatio c k β (ray θ i t))

theorem repeated (θ : LinkField n) (i : Bool) (k : Option ℕ) (β : ℝ) :
    Function.Periodic (line c k β θ i) (4*Real.pi) := by
  intro t
  simp only [line,zRatio,allTrace,linkTrace,gen,ray,Pi.add_apply,Complex.exp_neg,
    Complex.exp_add,seam_period]

def slope (n : ℕ) := (side n : ℝ)^2 * (96 * (1/2 : ℝ)^side n / eps n)

theorem slope_nn (n : ℕ) : 0 ≤ slope n := by
  have := eps_pos n
  unfold slope;positivity

theorem gradient (hk : valid (Mode n P) k) (hr : Quiet c n k β) (hp : Pure θ)
    (i : Bool) (t : ℝ) :
    DifferentiableAt ℝ (line c k β θ i) t ∧ |deriv (line c k β θ i) t| ≤ slope n := by
  let := sector_nonempty hk
  let A := localGen c k β n
  let T : Bond n → RealOp P n k := edgeGen c k β
  let x := ray θ i t
  have h := ((allTrace_holo A T) x).hasFDerivAt.comp_hasDerivAt (t:ℂ)
    (((hasDerivAt_id' (t:ℂ)).smul_const (seam i)).const_add θ)
  rw [one_smul] at h
  have hz : 0 < zRatio c k β x := pos (localGen_symm ..) (hp.ray i t) _
  have hu : HasDerivAt (line c k β θ i)
      ((along (allTrace A T) x (seam i)).re / zRatio c k β x) t :=
    h.real_of_complex.log hz.ne'
  refine ⟨hu.differentiableAt,?_⟩
  rw [hu.deriv,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  exact (Complex.abs_re_le_norm _).trans ((logarithmic c hk hr i (hp.ray i t)).trans_eq
    (by unfold slope x;ring))

end Wake
end Plaquette
