module

public import Plaquette.DimerLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Condensation in the complete electronic ensemble at fixed microscopic parameters. -/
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


open Filter Topology
open Crystal.Light (vol)
variable {U D μ t α r ξ ζ g : ℝ}

structure Range (n : ℕ) (U D μ t α r ξ ζ : ℝ) : Prop where
  dimensions : 2 ≤ n ∧ n ≤ 3
  single : Seven.Region U D μ t α
  scale : 0 < r
  ratio : 0.62 * (2*n : ℝ) ≤ r^2 ∧ r^2 ≤ 0.625 * (2*n : ℝ)
  complement : 0 < ξ ∧ ξ ≤ 10^(-60:ℤ)
  off : 0 < ζ ∧ ζ ≤ 10^(-60:ℤ)

theorem Range.realize (hP : Range n U D μ t α r ξ ζ) :
    ∃ S : Solid n, (∀ d g, S.physical d g = h n d U D μ t α r ξ ζ g) ∧
      S.r = r ∧ S.ξ = ξ ∧ S.ζ = ζ := by
  obtain ⟨T⟩ := Seven.couplings hP.single
  let l : Levels := ⟨U,D,μ,t,α,hP.single,T⟩
  exact ⟨⟨l,r,ξ,ζ,hP.dimensions.1,hP.dimensions.2,hP.scale,hP.ratio.1,hP.ratio.2,
    hP.complement,hP.off⟩,fun _ _ => rfl,rfl,rfl,rfl⟩

theorem crystal_order (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (he : Even d) (hl : 10^24 ≤ d) :
    let H := h n d U D μ t α r ξ ζ g
    (∀ β : ℝ, 0 < β → Light.Aurora.start n d ≤ β*g^2 → Ordered (Time.state H β)) ∧
    ∃ hs : H.IsSymm, Ordered (Time.bottom hs) := by
  obtain ⟨S,hs,_⟩ := hP.realize
  rw [← hs d g]
  exact ⟨fun _ => S.condensed he hl hg hi, S.physical_sym (by omega) _,S.ground_condensed he hl hg hi⟩

theorem crystal_liminf (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (σ : Option Bool) :
    let R := fun (m : ℕ) (β : ℝ) => densityAt (h n (2*m) U D μ t α r ξ ζ g) β σ
    0.000105 ≤ liminf (fun m => liminf (R m) atTop) atTop ∧
    ∀ β : ℕ → ℝ, (∀ᶠ m in atTop, 0 < β m ∧ Light.Aurora.start n (2*m) ≤ β m*g^2) →
      0.000105 ≤ liminf (fun m => R m (β m)) atTop := by
  obtain ⟨S,hs,_⟩ := hP.realize
  have bound {f : ℕ → ℝ} (hf : ∀ᶠ m in atTop, f m ∈ Set.Icc (0.000105:ℝ) 1) :
      0.000105 ≤ liminf f atTop :=
    le_liminf_of_le (isBoundedUnder_of_eventually_le
      (hf.mono fun _ h => h.2)).isCoboundedUnder_ge (hf.mono fun _ h => h.1)
  simp only [← hs]
  constructor
  · apply bound
    filter_upwards [eventually_ge_atTop (10^24:ℕ)] with m hm
    exact S.ground_density (even_two_mul m) (by omega) hg hi σ
  · intro β hβ
    apply bound
    filter_upwards [eventually_ge_atTop (10^24:ℕ),hβ] with m hm hb
    exact S.bounds (even_two_mul m) (by omega) hg hi hb.1 hb.2 σ


end Dimer
end Mol
end Plaquette
