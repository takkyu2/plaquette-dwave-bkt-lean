module

public import Plaquette.ElmCondense
public import Plaquette.PetalLaw
public import Plaquette.NutDimer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The d-wave eigenmode of the full two-electron density of the molecular crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice Plum
open Mol.Cellar
namespace Dimer
open Crystal Mirror
set_option synthInstance.maxSize 4096

namespace Fold
open Surface
open Crystal (step)
variable {I : Type} [Fintype I] [DecidableEq I]
  {R : Subalgebra ℝ (Op I)} {n d : ℕ} {g : ℝ} {a : Fin n} {b : Cycle d}

open Elm Iris.Solid Crystal.Light
open scoped Plaquette.Seven

abbrev rule (p : Sites n d × Sites n d) :=
  p.1.2 < p.2.2 ∨ (p.1.2 = p.2.2 ∧ order p.1 < order p.2)

def probe (n d : ℕ) := ∑ x : Grid n d, observable none x
def turns (n d : ℕ) (b : Bool) := Twin.across b n d

theorem shape (n d : ℕ) : TypeB (spinSites n d) (turns n d) (probe n d) := by
  constructor
  · intro b
    have hp (x : Grid n d) (i : Bool) : Commute (Nut.L (spinSites n d) b) (dPlus x i) := by
      rw [Density.dPlus_eq]
      exact D_spin order order_injective split_spins b (fun j => ((x,i),Seven.corner j))
    unfold probe
    exact Commute.sum_right _ _ _ fun x _ => ((hp x false).add_right (hp x true)).smul_right _
  intro b
  simp only [probe,Direct.measure,turns,map_sum,Twin.mean,Finset.smul_sum]

def DimerMode (μ : Op (Sites n d) →ₗ[ℝ] ℝ) :=
  Condensed μ Density.createTwo (probe n d) (spinSites n d) (turns n d) (0.00168 * vol n d)

variable {U D μ t α r ξ ζ : ℝ} {m : Op (Sites n d) →ₗ[ℝ] ℝ}

theorem mode (hP : Range n U D μ t α r ξ ζ)
    (hm : Preserves m (h n d U D μ t α r ξ ζ g)) (hl : Law m)
    (ho : Ordered m) : DimerMode m := by
  have hs : Nut.Scalar (spinSites n d) (h n d U D μ t α r ξ ζ g) := by
    obtain ⟨S,he,_⟩ := hP.realize
    rw [← he]
    exact spin_invariant S g _
  have ht (b : Bool) : moveBy (turns n d b) (h n d U D μ t α r ξ ζ g) =
      h n d U D μ t α r ξ ζ g := by
    rw [← Direct.direct_h]
    exact Twin.h_at b n d _ _ _ _ _ _ _ _ _
  have hr : Orients (rule (n:=n) (d:=d)) := Density.exact_basis
  refine condense hr hl hm hs ht (probe n d) (shape n d) (Density.wave n d)
    (Density.wave_apply n d) ?_ ?_ ?_
  · rw [Density.wave_sq]
    exact div_pos (vol_pos _ _) (by norm_num)
  · exact mul_pos (by norm_num) (vol_pos _ _)
  rw [Density.wave_sq]
  exact le_trans (by exact le_of_eq (by ring)) (ho.1 none)

end Fold
end Dimer
end Mol
end Plaquette
