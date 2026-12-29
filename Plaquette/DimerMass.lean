module

public import Plaquette.DimerPhysical
public import Plaquette.AuroraOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! No auxiliary observable in the macroscopic zero-mode lower bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Solid
variable (S : Solid n)


open Crystal.Light
variable {g β : ℝ}

theorem average_condensation (he : Even d) (hl : 10^24 ≤ d)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : Light.Aurora.start n d ≤ β*g^2) :
    0.000105 * vol n d ^ 2 ≤ ∑ x, ∑ y, correlation (S.physical d g) β none x y := by
  have hd : 0 < d := by omega
  have h₀ : 1 ≤ β*g^2 := le_trans (by norm_num) ((Light.Aurora.hot n d).trans hc)
  have h₁ := S.warm_east hd he hl hg hi hb hc
  have h₂ : 10000000*g ≤ 1/10^12 :=
    (mul_le_mul_of_nonneg_left (ArrayData.relax_more hi) (by norm_num : (0:ℝ) ≤ 10000000)).trans
      (by norm_num)
  simp only [S.physical_corr hd]
  exact (S.data hd).strong_sum ((S.transfer hd).law g β) (by positivity)
    ((S.transfer hd).cold hg.le hb h₀) ((S.conserved hd g).smul_left (-β))
    (S.vol_high hl) h₂ h₁


end Solid

end Dimer
end Mol
end Plaquette
