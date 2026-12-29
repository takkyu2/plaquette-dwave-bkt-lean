module

public import Plaquette.BlurFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Uniform far-field control at fixed diffusion time for a convergent sequence of reflected kernels. -/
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

theorem cover_finite {T : Set (Space n)} (h : T.Finite) : ∃ R, ∀ w ∈ T, w ∈ region n R := by
  have he : ∀ᶠ R in atTop, ∀ w ∈ h.toFinset, w ∈ region n R := by
    rw [eventually_all_finset]
    intro w _
    simp only [mem_region]
    apply eventually_all.mpr
    intro a
    filter_upwards [eventually_ge_atTop (|w a|.toNat)] with R hR
    omega
  simpa only [Set.Finite.mem_toFinset] using he.exists

variable {D : ℕ → ℕ} {K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ}
variable {G : Space n → Space n → ℝ} {q ε : ℝ}

theorem annulus (hl : cluster K G) (hq : Tendsto (G 0) cofinite (𝓝 q)) (he : 0 < ε) :
    ∃ R, ∀ k, ∀ᶠ i in atTop, ∀ w ∈ region n k, w ∉ region n R →
      K i 0 (embed (D i) w) ≤ q+2*ε := by
  have hh := hq.eventually (gt_mem_nhds (show q < q+ε by linarith))
  obtain ⟨R,hR⟩ := cover_finite (eventually_cofinite.mp hh)
  refine ⟨R,fun k => (eventually_all_finset _).mpr ?_⟩
  intro w _
  by_cases hw : w ∈ region n R
  · exact Eventually.of_forall fun _ h => (h hw).elim
  have hw' : G 0 w < q+ε := by
    by_contra hn
    exact hw (hR w hn)
  have hz (d : ℕ) : embed d (0:Space n) = 0 := by funext a; simp [embed]
  filter_upwards [(hl 0 w).eventually
    (gt_mem_nhds (show G 0 w < q+2*ε by linarith))] with i hi _
  rw [hz] at hi
  exact le_of_lt hi

theorem spread {R : ℕ} {K : Grid n d → Grid n d → ℝ}
    (hg : Gram K) (hr : Layer.Reflections (Plaquette.Lattice.Time.formOf K))
    (h : ∀ w ∈ region n k, w ∉ region n R → K 0 (embed d w) ≤ q)
    (x y : Grid n d) (h₁ : inBox k (x-y)) (h₂ : ¬inBox R (x-y)) :
    K x y ≤ q := by
  obtain ⟨z,hz,he⟩ := bring_home hg hr x y
  obtain ⟨w,hw,hw'⟩ := as_embed.mp ((equiv_box he).mp h₁)
  rw [hz,← hw']
  exact h w hw fun hw₀ => h₂ ((equiv_box he).mpr (as_embed.mpr ⟨w,hw₀,hw'⟩))

end Blur

end Light
end Crystal
end Plaquette
