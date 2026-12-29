module

public import Plaquette.EnergyFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! Both arcs of the cycle are used in the one-dimensional difference bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


def length (d : ℕ) : ℝ := 2*((d:ℝ)+1)

theorem length_pos (d : ℕ) : 0 < length d := by unfold length; positivity
theorem length_card (d : ℕ) : (Fintype.card (Cycle d) : ℝ) = length d := by
  simp [Cycle,length]
theorem count_cube (d : ℕ) : total d = length d ^ 3 := total_eq _

theorem traverse (x : Cycle d) (F : Cycle d → ℝ) :
    (∑ i ∈ range (2*(d+1)), F (x+i)) = ∑ y, F y := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => F (x+i))]
  let p (i : Fin (2*(d+1))) := x + (i.val : Cycle d)
  have he : Function.Injective p := by
    intro i j h
    have hv := congrArg ZMod.val (add_left_cancel h)
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at hv
    exact Fin.ext hv
  exact Fintype.sum_equiv (Equiv.ofBijective p
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨he,by simp [Cycle]⟩)) _ _ (fun _ => rfl)

theorem loop_paths (F : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) (he : F m = F 0) :
    4*(F 0 - F k)^2 ≤ (m:ℝ)*(∑ i ∈ range m, (F i - F (i+1))^2) := by
  let w (i : ℕ) : ℝ := if i < k then 1 else -1
  have h1 (i : ℕ) : w i ^ 2 = 1 := by unfold w; split <;> norm_num
  have h2 (i : ℕ) : w i * (F i - F (i+1)) =
      2*(if i < k then F i - F (i+1) else 0) - (F i - F (i+1)) := by
    unfold w; split <;> ring
  have hh := sum_mul_sq_le_sq_mul_sq (range m) w (fun i => F i - F (i+1))
  have hf : (range m).filter (fun i => i < k) = range k := by
    ext i; simp [mem_range]; omega
  simp only [h1,h2,sum_sub_distrib (f := fun i => 2 * (if i < k then F i - F (i+1) else 0)),
    sum_const,nsmul_eq_mul,card_range,mul_one] at hh
  rw [← Finset.mul_sum,← sum_filter,hf,sum_range_sub',sum_range_sub',he] at hh
  linarith only [hh]

theorem cycle_difference (f : Cycle d → ℝ) (x y : Cycle d) :
    4*(f x - f y)^2 ≤ length d * ∑ z, (f z - f (z+1))^2 := by
  have he := loop_paths (fun i : ℕ => f (x+i)) (ZMod.val_lt (y-x)).le
    (by simp [Cycle])
  rw [← traverse x]
  simp only [Nat.cast_zero,add_zero,ZMod.natCast_zmod_val,add_sub_cancel, Nat.cast_add,
    Nat.cast_one,← add_assoc] at he ⊢
  simpa [length] using he

theorem variance_identity {X : Type} [Fintype X] (f : X → ℝ) :
    ∑ x, ∑ y, (f x - f y)^2 =
      2 * (Fintype.card X * (∑ x, (f x)^2) - (∑ x, f x)^2) := by
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

end Flow

end Crystal
end Plaquette
