module

public import Plaquette.FlashShort
public import Plaquette.DimerResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The physical pair kernel on the whole electronic Hilbert space satisfies the point-order criterion. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

open Filter Topology
open Crystal.Light (vol vol_pos)

theorem above_one (hg : 0 < g) (hi : g ≤ 1) (hb : 0 < β)
    (hc : Light.Aurora.start n d ≤ β*g^2) : 1 ≤ β := by
  have hh : g^2 ≤ 1 := by simpa using pow_le_pow_left₀ hg.le hi 2
  linarith only [Light.Aurora.hot n d,hc,mul_le_mul_of_nonneg_left hh hb.le]

theorem lower {μ : Sq (Box n d) →ₗ[ℝ] ℝ} (h : Law μ) (ho : Ordered μ) :
    0.000105 ≤ Time.formOf (Far.reset (Far.raw μ (observable σ))) (Far.mean n d) := by
  have hw : ∑ x, ∑ y, Far.raw μ (observable σ) x y = uniformMass μ σ := by
    simp only [uniformMass,transpose_sum,Finset.sum_mul,Finset.mul_sum,map_sum,Far.raw]
    exact sum_comm
  have hr := Far.sum_raise h (observable_norm (n:=n) (d:=d) σ)
  rw [hw] at hr
  simp only [Time.formOf,Far.mean,← Finset.mul_sum,← sq,inv_pow]
  change 0.000105 ≤ (vol n d ^ 2)⁻¹ * _
  rw [le_inv_mul_iff₀ (sq_pos_of_pos (vol_pos _ _)),mul_comm]
  exact (ho.1 σ).trans hr

variable (he : Even d) (hl : 10^24 ≤ d) (hg : 0 < g) (hi : g ≤ 1/10^1000)
include he hl hg hi

theorem controlled (hb : 0 < β) (hc : Light.Aurora.start n d ≤ β*g^2) :
    Far.Controlled (Far.reset (correlation (S.physical d g) β σ)) (fee S σ g) 0.000105 := by
  have hd : 0 < d := by omega
  have ha := Time.law (S.physical_sym hd g) β
  have hu : g ≤ 1 := hi.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  exact ⟨Far.gram ha (observable_norm σ),finite S σ hd he hg hu (above_one hg hu hb hc),
    lower σ ha (S.condensed he hl hg hi hb hc)⟩

theorem controlled_ground (hd : 0 < d) :
    Far.Controlled (Far.reset (Far.raw (Time.bottom (S.physical_sym hd g)) (observable σ)))
      (fee S σ g) 0.000105 := by
  have ha := Time.bottom_law (S.physical_sym hd g)
  exact ⟨Far.gram ha (observable_norm σ),ground S σ hd he hg (hi.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))),
    lower σ ha (S.ground_condensed he hl hg hi)⟩

end Flash
end Fold


end Dimer
end Mol
end Plaquette
