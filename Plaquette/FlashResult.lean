module

public import Plaquette.FlashOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Off-diagonal long-range order at positive temperature in dimension three and in the ground limit in both dimensions. -/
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
open Fold.Flash (fee)

variable {U D μ t α r ξ ζ g : ℝ} {d : ℕ → ℕ}

theorem crystal_pointwise (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hd : Tendsto d atTop atTop)
    (he : ∀ᶠ i in atTop, Even (d i)) (β : ℕ → ℝ)
    (hb : ∀ᶠ i in atTop, 0 < β i ∧ Light.Aurora.start n (d i) ≤ β i*g^2) (σ : Option Bool) :
    Far.Long (Far.lifted (D:=d) (fun i =>
      correlation (h n (d i) U D μ t α r ξ ζ g) (β i) σ)) 0.000105 := by
  obtain ⟨S,hs,_⟩ := hP.realize
  simp only [← hs]
  apply Far.long (P:=fee S σ g) (by norm_num) hd
  · filter_upwards [hd.eventually (eventually_ge_atTop (10^24:ℕ)),he,hb] with i hl he' hb'
    exact Fold.Flash.controlled S σ he' hl hg hi hb'.1 hb'.2
  filter_upwards [hd.eventually (eventually_gt_atTop (0:ℕ))] with i hl
  exact Far.raw_cap (Time.law (S.physical_sym hl g) (β i)) (observable_norm σ)

theorem crystal_ground_pointwise (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hd : Tendsto d atTop atTop)
    (he : ∀ᶠ i in atTop, Even (d i)) (hp : ∀ i, 0 < d i) (σ : Option Bool) :
    ∃ hs : ∀ i, (h n (d i) U D μ t α r ξ ζ g).IsSymm,
      Far.Long (Far.lifted (D:=d) (fun i =>
        Far.raw (Time.bottom (hs i)) (observable σ))) 0.000105 := by
  obtain ⟨S,hs,_⟩ := hP.realize
  simp only [← hs]
  refine ⟨fun i => S.physical_sym (hp i) g,?_⟩
  apply Far.long (P:=fee S σ g) (by norm_num) hd
  · filter_upwards [hd.eventually (eventually_ge_atTop (10^24:ℕ)),he] with i hl he'
    exact Fold.Flash.controlled_ground S σ he' hl hg hi (hp i)
  exact Eventually.of_forall fun i =>
    Far.raw_cap (Time.bottom_law (S.physical_sym (hp i) g)) (observable_norm σ)

end Dimer
end Mol
end Plaquette
