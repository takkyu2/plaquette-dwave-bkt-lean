module

public import Plaquette.JadeThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pass two uniform bounds through the projection onto all closed currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {b : ℝ} {f : Part n → ℝ}

theorem projected (F : Errors n) (N : ℕ) (x : Site n) :
    ∃ L : Mean (Field n), Helps L ∧ L 1 = 1 ∧
      L (display F N x x) = (↑(portion F N x x):ℂ) := by
  let S := (box univ (2*N)).image (discrepancy x x)
  obtain ⟨L,hL,h₀,hs⟩ := selector S
  have ht : tone (0 : Field n →ₗ[ℝ] ℝ) = 1 := by ext f;simp [tone]
  refine ⟨L,hL,ht ▸ h₀,?_⟩
  rw [show_terms,map_sum,portion,Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul,smul_eq_mul]
  split_ifs with h
  · rw [(discrepancy_zero ..).mpr h,h₀,mul_one]
  rw [hs _ (mem_image_of_mem _ hj) (mt (discrepancy_zero ..).mp h),mul_zero,Complex.ofReal_zero]

theorem squeeze (h : ∀ θ, a ≤ (polynomial F θ N univ).re ∧
    (polynomial F θ N univ).re ≤ b) (x : Site n) :
    a ≤ portion F N x x ∧ portion F N x x ≤ b := by
  obtain ⟨L,hL,h₀,he⟩ := projected F N x
  have ha := hL (display F N x x - (a:ℂ) • 1) fun f => by
    simpa [display,amplitude] using (h (color f)).1
  have hb := hL ((b:ℂ) • 1 - display F N x x) fun f => by
    simpa [display,amplitude] using (h (color f)).2
  simpa only [map_sub,map_smul,h₀,he,smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re,sub_nonneg]
    using And.intro ha hb

end Angular
end Plaquette
