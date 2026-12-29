module

public import Plaquette.FarLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Reflected dipoles turn small fluctuations of parallel gradients into a bound at any distant site. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {a : Fin n} {b : Cycle d} {x y z : Space n} {R : ℕ} {P : ℝ → ℝ}

theorem opposed_sub {f v g w : Profile n d} (h : Opposed a b f g) (k : Opposed a b v w) :
    Opposed a b (f-v) (g-w) := by
  change f ∘ _ - v ∘ _ = g ∘ _ - w ∘ _ ∧ f ∘ _ - v ∘ _ = 0 ∧ g ∘ _ - w ∘ _ = 0
  rw [h.1,k.1,h.2.1,h.2.2,k.2.1,k.2.2,sub_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem across {t : ℤ} (h : Between a t x z y) :
    ∀ᶠ d in atTop, ∀ G : Grid n d → Grid n d → ℝ,
      Gram G → Reflections (formOf G) →
      (G (embed d x) (embed d y) - G (embed d z) (embed d y))^2 ≤
        cov (formOf G)
          (atomAt (embed d (flip a t x)) - atomAt (embed d (flip a t z)))
          (atomAt (embed d x) - atomAt (embed d z)) := by
  rcases h with ⟨hx,hz,hy⟩|⟨hx,hz,hy⟩
  · filter_upwards [oppose hx,oppose hz,oppose_back hy] with d hi hk hj G hg hr
    rw [← hg.gradient,hr.symm _ (atomAt (embed d x) - atomAt (embed d z))]
    exact reflected_bound hr (opposed_sub hi hk) hj (by rw [hg.entry]; exact (abs_le.mp (hg.cap ..)).2)
  filter_upwards [oppose_back hx,oppose_back hz,oppose hy] with d hi hk hj G hg hr
  rw [← hg.gradient,hr.symm _ (atomAt (embed d x) - atomAt (embed d z))]
  exact reverse_bound hr (opposed_sub hi hk) hj (by rw [hg.entry]; exact (abs_le.mp (hg.cap ..)).2)

theorem far_bound {s : ℝ} (hs : 0 < s) (hr : 0 < R) (hR : 5*P (s^2) ≤ R*s^2)
    (h : x a + R + 2 ≤ y a ∨ y a + R + 2 ≤ x a) (j : Fin n) :
    ∀ᶠ d in atTop, ∀ G : Grid n d → Grid n d → ℝ,
      Gram G → Short G P →
      (G (embed d x) (embed d y) - G (embed d (up j x)) (embed d y))^2 ≤ 5*s := by
  obtain ⟨m,hm,ht⟩ := mirrors h j
  filter_upwards [separate a hm x,separate a hm (up j x),
    eventually_all.mpr (fun i => across (ht i))] with d hx hz ha G hg hc
  exact variation hg hc hx hz (parallel a j m x d) hs hr hR _ _ _
    (fun i => ha i G hg hc.mirror)

end Far
end Crystal
end Plaquette
