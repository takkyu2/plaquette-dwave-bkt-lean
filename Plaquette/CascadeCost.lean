module

public import Plaquette.CaliberMass
public import Plaquette.OctetPrice
public import Plaquette.SeamForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Close the eight-electron estimate for the real physical pair on the two faces. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Surface.Phase Filter Topology
namespace Layer

open Flow (length length_pos)
variable (a : Fin n) (b : Cycle d)




theorem face_mass (c : Bool) (hM : 0 < M) (hN : 0 < N) :
    ∑ i, |normalized M N (plane a (lhs b c) ∘ cells a b false) i| ≤ 1.36 := by
  refine weight_mass ?_ ?_ hM hN
  · intro v
    simp only [Function.comp_apply,plane,sheetAt,Pi.smul_apply,smul_eq_mul]
    have hp := length_pos d
    split <;> positivity
  have he := face_match a b c (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  cases c <;> simp [seamWeight,Fintype.sum_prod_type,weight_total]

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

theorem two_rays (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) :
    ∀ᶠ j in atTop, ∀ i k, size
      (pulseW (panel a b g β 64 N) (lineSet a d 64 N) j i k) ≤ 260 * thermalZ hd hn g β := by
  have hc (y : Grid n d) (i : Fin 64) : calibrated (pinpoint (positions n d 64 y i)) := by
    rw [positions_channels hd hn (y,i)]
    exact (network hd hn).calibrated_site _
  exact eventually_all.mpr fun i => eventually_all.mpr fun k =>
    Octet.eventual (positions_mounted a b 64) hc (rate_network a b hd hn he hg hβ)
      ((network hd hn).ham_sym g) hβ (wall_graded _ _ _ _ _) i k

theorem cascade_bound (he : Even d) (hg : 0 < g) (hβ : 80*N ≤ β) (hN : 0 < N) :
    CascadeBound a b hd hn g β N := by
  have ht := two_rays a b hd hn he hg hβ
  have hp := thermalZ_pos hd hn g β
  filter_upwards [ht] with j hj
  have hu := together_size (show 0 ≤ 260 * thermalZ hd hn g β by positivity) hj
    (face_mass a b false (by decide : 0 < 64) hN) (face_mass a b true (by decide) hN)
  have h₁ := beam_active a b hg β 64 N j false
  have h₂ := beam_active a b hg β 64 N j true
  unfold Active at h₁ h₂
  dsimp only at h₁ h₂
  rw [h₁.second,h₂.first,mulVec_mulVec] at hu
  unfold cascade
  linarith only [hp,hu]
end Layer


end Crystal
end Plaquette
