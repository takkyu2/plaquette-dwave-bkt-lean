module

public import Plaquette.BlurSpecies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Fixed-scale d-wave order with an explicit diagonal correction that vanishes at large diffusion time. -/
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
variable {g β : ℝ} {k : ℕ}

theorem fixed_order (he : Even d) (hl : 10^24 ≤ d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hb : 0 < β) (hc : Blur.threshold k ≤ β*g^2) (σ : Option Bool) :
    (0.000105 - Light.back (Blur.low k) (0 : Grid n d)) * vol n d ≤
      Light.mass (Blur.low k) (spectral (Far.reset (correlation (S.physical d g) β σ))) := by
  let _ : NeZero n := ⟨by have hn := S.lower;omega⟩
  have hd : 0 < d := by omega
  have h₀ : 1 ≤ β*g^2 := le_trans (by norm_num) ((Blur.threshold_ge k).trans hc)
  have h₁ := S.east_scale hd he hl hg hi hb hc
  have h₂ : 10000000*g ≤ 1/10^12 :=
    (mul_le_mul_of_nonneg_left (ArrayData.relax_more hi) (by norm_num : (0:ℝ) ≤ 10000000)).trans
      (by norm_num)
  refine le_trans ?_ (S.species_mass hd g β σ k)
  have hh : correlation (S.physical d g) β none =
      (S.data hd).dCorr ((S.transfer hd).avg g β) := funext fun x => funext (S.physical_corr hd g β x)
  rw [hh]
  refine le_trans ?_ (Blur.compare k ((S.data hd).pair_fidelity ((S.transfer hd).law g β)
    (by positivity) ((S.transfer hd).cold hg.le hb h₀) ((S.conserved hd g).smul_left (-β))))
  have hp := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*m0 (S.data hd).l^2 by positivity)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (lower_overlap (S.data hd).l).le 2) (vol_pos n d).le
  unfold Fabric.Transfer.avg at hp
  linarith only [hp,hv,mul_le_mul_of_nonneg_right h₂ (vol_pos n d).le,vol_pos n d]

end Solid

end Dimer
end Mol
end Plaquette
