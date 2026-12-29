module

public import Plaquette.BlurLong
public import Plaquette.BlurLower
public import Plaquette.FlashResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The simultaneous infinite-volume and zero-temperature order theorem in two and three dimensions. -/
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
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

open Filter Topology
open Crystal.Light (Blur.threshold)
open Fold.Flash (fee)

variable {U D μ t α r ξ ζ g : ℝ} {d : ℕ → ℕ}

theorem crystal_joint_pointwise (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hd : Tendsto d atTop atTop)
    (he : ∀ᶠ i in atTop, Even (d i)) (β : ℕ → ℝ)
    (hb : Tendsto β atTop atTop) (σ : Option Bool) :
    Far.Long (Far.lifted (D:=d) (fun i =>
      correlation (h n (d i) U D μ t α r ξ ζ g) (β i) σ)) 0.000105 := by
  obtain ⟨S,hs,_⟩ := hP.realize
  simp only [← hs]
  apply Light.Blur.joint (P:=fee S σ g) S.lower S.upper hd
  · filter_upwards [hd.eventually (eventually_gt_atTop (0:ℕ)),he,
      hb.eventually (eventually_ge_atTop (1:ℝ))] with i hl he' hb'
    have ha := Far.gram (Time.law (S.physical_sym hl g) (β i)) (observable_norm σ)
    have hu : g ≤ 1 := hi.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    exact ⟨ha,Fold.Flash.finite S σ hl he' hg hu hb',ha.pos _⟩
  · intro k
    filter_upwards [hd.eventually (eventually_ge_atTop (10^24:ℕ)),he,
      hb.eventually (eventually_gt_atTop (0:ℝ)),(hb.atTop_mul_const (sq_pos_of_pos hg)).eventually
        (eventually_ge_atTop (Light.Blur.threshold k))] with i hl he' hb' hc
    exact S.fixed_order he' hl hg hi hb' hc σ
  filter_upwards [hd.eventually (eventually_gt_atTop (0:ℕ))] with i hl
  exact Far.raw_cap (Time.law (S.physical_sym hl g) (β i)) (observable_norm σ)

end Dimer
end Mol
end Plaquette
