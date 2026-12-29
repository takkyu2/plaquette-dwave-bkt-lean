module

public import Plaquette.TidePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Exact preservation of the coefficient norms by zero extension. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


open Rose Crystal Canopy
variable {T W S X : Type} {e : T ↪ W} {U : Pair T} {a : S → (T ↪ W)} {n d : ℕ}

variable {r : T → T} {j : W → W}

theorem patch_flip (hj : Function.Involutive j) (hc : ∀ i, j (e i) = e (r i))
    (hf : Flip r U) : Flip j (patch e U) := by
  have hz {w : W} (h : ∀ t, e t ≠ w) (b : Bool) : patch e U b (j w) = 0 := by
    apply off_patch
    intro i hi
    exact h (r i) (by rw [← hc,hi,hj])
  constructor <;> intro w <;> by_cases h : ∃ t, e t = w
  · obtain ⟨t,rfl⟩ := h; rw [hc,on_patch,on_patch,hf.1]
  · rw [hz (not_exists.mp h),off_patch (not_exists.mp h),neg_zero]
  · obtain ⟨t,rfl⟩ := h; rw [hc,on_patch,on_patch,hf.2]
  · rw [hz (not_exists.mp h),off_patch (not_exists.mp h)]

variable [Fintype T] [Fintype W]

theorem patch_sum (e : T ↪ W) (U : Pair T) (f : (Bool → ℝ) → ℝ) (h : f 0 = 0) :
    ∑ w, f (fun b => patch e U b w) = ∑ i, f (fun b => U b i) := by
  rw [← Finset.sum_subset (subset_univ (univ.map e)) (by
    intro j _ hn
    have he : ∀ t, e t ≠ j := fun t h => hn (Finset.mem_map.mpr ⟨t,mem_univ _,h⟩)
    rw [show (fun b => patch e U b j) = 0 from funext (off_patch he U),h])]
  simp only [sum_map,on_patch]

theorem patch_size {P D Y w : ℝ} (e : T ↪ W) (h : Size (Rose.tint U) P D n d Y w) :
    Size (Rose.tint (patch e U)) P D n d Y w where
  pos := h.pos
  coeff := h.coeff
  tiny := h.tiny
  low := h.low
  basic i := by
    have he : ∑ t, ‖Rose.tint (patch e U) i t‖ = ∑ t, ‖Rose.tint U i t‖ :=
      patch_sum e U (fun f => ‖dye i (f i)‖) (by simp [dye_norm])
    rw [he]
    exact h.basic _
  energy := by
    have he : price (Rose.tint (patch e U)) D = price (Rose.tint U) D :=
      patch_sum e U (fun f => (∑ i : Canopy.Part, ‖dye i.1 (f i.1)‖ ^ 2) * D^2)
        (by simp [dye_norm])
    rw [he]
    exact h.energy

end Tide
end Surface
end Plaquette
