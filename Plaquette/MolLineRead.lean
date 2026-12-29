module

public import Plaquette.MolLineCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The current coefficient is a real linear form on insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

open Harmonic
namespace LineSeries
variable {H N₀ B₀ U₀ : Sq κ} {R₀ : E → Sq κ} {c : ℝ} {d₀ : E → ℝ} {j : Freq E}

variable [Nonempty κ] [Fintype E]

theorem add_src (D : Finset E) (B : Sq κ) (R : E → Sq κ) (j : Freq E) (X Y : Sq κ) :
    amplitude D B R (X+Y) j = amplitude D B R X j + amplitude D B R Y j := by
  have h : Laurent (fun z => (exp (lineSum B R D z) * tint κ (X+Y)).trace)
      (fun i => ↑(amplitude D B R X i + amplitude D B R Y i)) := by
    intro z
    dsimp only
    rw [map_add,mul_add,trace_add]
    exact ((expansion D B R X z).add (expansion D B R Y z)).congr_fun fun i => by
      simp only [Complex.ofReal_add,mul_add]
  exact Complex.ofReal_inj.mp (congrFun ((expansion D B R (X+Y)).unique h) j)

theorem scale_src (D : Finset E) (B : Sq κ) (R : E → Sq κ) (j : Freq E) (a : ℝ) (X : Sq κ) :
    amplitude D B R (a • X) j = a * amplitude D B R X j := by
  have h : Laurent (fun z => (exp (lineSum B R D z) * tint κ (a • X)).trace)
      (fun i => ↑(a * amplitude D B R X i)) := by
    intro z
    dsimp only
    rw [map_smul,Matrix.mul_smul,trace_smul,← Complex.coe_smul,smul_eq_mul]
    refine ((expansion D B R X z).mul_left (a:ℂ)).congr_fun ?_
    intro i
    simp only [Complex.ofReal_mul]
    ring
  exact Complex.ofReal_inj.mp (congrFun ((expansion D B R (a • X)).unique h) j)

def read (D : Finset E) (B : Sq κ) (R : E → Sq κ) (j : Freq E) : Sq κ →ₗ[ℝ] ℝ where
  toFun X := amplitude D B R X j
  map_add' := add_src D B R j
  map_smul' := scale_src D B R j

end LineSeries
end Cellar.Wire
end Mol
end Plaquette
