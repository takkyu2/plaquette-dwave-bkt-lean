module

public import Plaquette.RoseCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The bond cut midway between two distinct edges of equal parity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}

theorem middle_dist {i j : Cycle d} (hne : i ≠ j) (h : common i j) :
    ∃ k : ℕ, 0 < k ∧ k ≤ d ∧ i = j + ((k:Cycle d) + k) := by
  obtain ⟨t,ht⟩ := h
  let u := -t
  have hu : i = j + (u + u) := by rw [ht]; unfold u; abel
  obtain ⟨k,hk,he⟩ : ∃ k : ℕ, k ≤ d ∧ u+u = (k : Cycle d)+k := by
    by_cases ha : u.val ≤ d
    · exact ⟨u.val,ha,by rw [ZMod.natCast_zmod_val]⟩
    have hm := u.val_lt
    refine ⟨u.val-(d+1),by omega,?_⟩
    rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,
      show ((d+1:ℕ) : Cycle d) = half d from rfl]
    calc
      u + u = u + u - (half d + half d) := by rw [full,sub_zero]
      _ = _ := by abel
  rw [he] at hu
  exact ⟨k,Nat.pos_of_ne_zero (fun hz => hne (by simpa [hz] using hu)),hk,hu⟩

theorem middle {i j : Cycle d} (hne : i ≠ j) (h : common i j) :
    ∃ (b : Cycle d) (x y : Fin (d+1)), ahead b x = i ∧ ahead b y = i+1 ∧
      Crystal.back b x = j+1 ∧ Crystal.back b y = j := by
  obtain ⟨k,hk,hd,he⟩ := middle_dist hne h
  refine ⟨j+k+1,⟨k-1,by omega⟩,⟨k,by omega⟩,?_⟩
  simp only [ahead,Crystal.back,Nat.cast_sub hk,Nat.cast_one,he]
  exact ⟨by abel,by abel,by abel,by abel⟩

end Rose
end Surface
end Plaquette
