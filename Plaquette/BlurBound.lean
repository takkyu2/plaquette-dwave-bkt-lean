module

public import Plaquette.BlurUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The fixed-time lower bounds force a nonzero plateau even for arbitrarily slow cooling. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

namespace Blur
variable {k : ℕ} {x : ℝ}

open Far
variable {p q τ : ℝ} {P : ℝ → ℝ}
variable {D : ℕ → ℕ} {K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ}
variable {G : Space n → Space n → ℝ}

theorem choose_time (hn : 2 ≤ n) (hu : n ≤ 3) (ht : 0 < τ) :
    ∃ k, ∀ᶠ d in atTop, ∀ z : Grid n d, back (low k) z ≤ τ := by
  let _ : NeZero n := ⟨by omega⟩
  have ha : 0 < τ/2 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(τ/2)^2)
  obtain ⟨m,hm⟩ := exists_nat_gt ((τ/2)⁻¹)
  have hk' : 2 ≤ ((k:ℝ)+1)*(τ/2)^2 := by
    rw [← div_le_iff₀ (sq_pos_of_pos ha)]; linarith only [hk]
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (10^24:ℕ)] with d hd hl z
  have hv : (τ/2)⁻¹ ≤ vol n d := by
    change _ ≤ Crystal.volume n d
    rw [Layer.volume_count]
    have h₁ : (1:ℝ) ≤ Flow.length d := by unfold Flow.length; linarith [Nat.cast_nonneg (α:=ℝ) d]
    have h₂ := pow_le_pow_right₀ h₁ (show 1 ≤ n by omega)
    rw [pow_one] at h₂
    refine le_trans ?_ h₂
    unfold Flow.length
    linarith only [hm,Nat.cast_le (α:=ℝ) |>.mpr hd,Nat.cast_nonneg (α:=ℝ) d]
  have he := inv_anti₀ (inv_pos.mpr ha) hv
  rw [inv_inv] at he
  linarith only [peak ha hk' hn hu hl z,he]

def Fixed (K : Grid n d → Grid n d → ℝ) (k : ℕ) (p : ℝ) :=
  (p - back (low k) (0 : Grid n d))*vol n d ≤ mass (low k) (spectral K)

theorem plateau (hn : 2 ≤ n) (hu : n ≤ 3) (hd : Tendsto D atTop atTop)
    (hg : ∀ᶠ i in atTop, Controlled (K i) P 0)
    (hm : ∀ k, ∀ᶠ i in atTop, Fixed (K i) k p)
    (hl : cluster K G) (hq : 0 ≤ q) (hc : Tendsto (G 0) cofinite (𝓝 q)) : p ≤ q := by
  let _ : NeZero n := ⟨by omega⟩
  apply limiting (u:=3)
  intro ε he
  obtain ⟨R,hR⟩ := annulus hl hc he
  let v : ℝ := (region n R).card
  have hv : 0 ≤ v := Nat.cast_nonneg _
  let τ := ε/(v+1)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨k,hk⟩ := choose_time hn hu ht
  obtain ⟨i,⟨hi,hh⟩,hi',hh'⟩ :=
    ((hg.and (hm k)).and ((hd.eventually hk).and (hR (k+1)))).exists
  have h₁ := cost hi.1 hi.2.1.mirror (by positivity) ht.le hi' hh'
  have h₂ := le_of_mul_le_mul_right (le_trans hh h₁) (vol_pos _ _)
  have h₃ : τ*(v+1) = ε := div_mul_cancel₀ _ (by positivity : v+1 ≠ 0)
  change p - back (low k) (0:Grid n (D i)) ≤ q+2*ε+v*τ at h₂
  linarith only [h₂,h₃,hi' 0]

end Blur

end Light
end Crystal
end Plaquette
