module

public import Plaquette.SailPrice
public import Plaquette.StiffnessLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Pair-angle stiffness of the unshifted electronic crystal on either side of the dimension threshold. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


open Filter
open Crystal.Light (vol)
variable {U D μ t α r ξ ζ g β : ℝ}

def crystalScale := Fold.floor (10^140)
theorem crystalScale_pos : 0 < crystalScale := Fold.floor_pos _

def stiffness (H : Op (Sites n d)) (g ξ ζ β : ℝ) (a : Fin n) (b : Cycle d) :=
  Mirror.response β (twistZ H a b g ξ ζ β) / Flow.length d^(n-2)

theorem crystal_stiffness (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (he : Even d) (hl : 10^24 ≤ d)
    (hc : Light.Aurora.start n d ≤ β*g^2) (ht : 10^28 ≤ β*g^2) (hv : β*g^2 ≤ vol n d / 10^20)
    (a : Fin n) (b : Cycle d) :
    let H := h n d U D μ t α r ξ ζ g
    (∀ θ, (twistZ H a b g ξ ζ β θ).im = 0 ∧ 0 < (twistZ H a b g ξ ζ β θ).re) ∧
    crystalScale*g^2 ≤ stiffness H g ξ ζ β a b := by
  obtain ⟨S,hs,_,hx,hz⟩ := hP.realize
  have k : Fold.Band n d g β := ⟨hl,he,hg,hi,hc,ht,hv⟩
  have hm : Optic.Mesh (10^140) (1/10^120) := by constructor <;> norm_num
  obtain ⟨N,w⟩ := Fold.window_exists hm hg hi hc
  dsimp only
  rw [← hs d g,← hx,← hz]
  exact ⟨fun θ => ⟨Fold.trace_real g a b (S.physical_sym k.hd g) _ _ _ θ,
    Fold.trace_pos g a b (S.physical_sym k.hd g) _ _ _ θ⟩,Fold.stiffness S a b k w⟩

theorem crystal_joint (hP : Range n U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (B : ℕ → ℝ)
    (hb : ∀ᶠ m in atTop, Light.Aurora.start n (2*m) ≤ B m*g^2 ∧ 10^28 ≤ B m*g^2 ∧
       B m*g^2 ≤ vol n (2*m) / 10^20) (a : ℕ → Fin n) (b : Crystal.Seams) :
    ((crystalScale*g^2 : ℝ) : EReal) ≤
      liminf (fun m => (stiffness (h n (2*m) U D μ t α r ξ ζ g) g ξ ζ (B m) (a m) (b m) : EReal))
        atTop := by
  apply Crystal.lower_extended
  filter_upwards [eventually_ge_atTop (10^24:ℕ),hb] with m hm hh
  exact EReal.coe_le_coe_iff.mpr
    (crystal_stiffness hP hg hi (even_two_mul m) (by omega) hh.1 hh.2.1 hh.2.2 (a m) (b m)).2

theorem crystal_cubic (hP : Range 3 U D μ t α r ξ ζ)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (ht : 10^28 ≤ β*g^2)
    (a : ℕ → Fin 3) (b : Crystal.Seams) :
    ((crystalScale*g^2 : ℝ) : EReal) ≤
      liminf (fun m => (stiffness (h 3 (2*m) U D μ t α r ξ ζ g) g ξ ζ β (a m) (b m) : EReal))
        atTop := by
  refine crystal_joint hP hg hi (fun _ => β) ?_ a b
  filter_upwards [Crystal.cold_volume (10^20*β) g] with m hm
  refine ⟨le_trans ?_ ht,ht,?_⟩
  · norm_num [Light.Aurora.start]
  change β*g^2 ≤ volume 3 (2*m) / 10^20
  linarith only [hm,volume_pos 3 (2*m)]


end Dimer
end Mol
end Plaquette
