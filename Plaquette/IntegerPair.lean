module

public import Plaquette.Puncture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integral lattices on the pinned and neutral hyperplanes. Negation on the dual fixes the convention for the vorticity. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


abbrev ReducedZ (n : ℕ) := Hole n → ℤ
abbrev NeutralZ (n : ℕ) := {m : Site n → ℤ // ∑ x, m x = 0}

def fillZ (k : ReducedZ n) : Pinned n :=
  ⟨fun x => if h : x = 0 then 0 else k ⟨x,h⟩,by simp⟩

theorem fillZ_at (k : ReducedZ n) (i : Hole n) : (fillZ k).val i.val = k i := by
  simp [fillZ,i.property]

def pinIndex (n : ℕ) : ReducedZ n ≃ Pinned n where
  toFun := fillZ
  invFun h i := h.val i.val
  left_inv k := funext (fillZ_at k)
  right_inv h := by
    apply Subtype.ext
    funext x
    by_cases hx : x = 0
    · rw [hx,h.property]; exact (fillZ _).property
    exact fillZ_at _ ⟨x,hx⟩

theorem pin_cast (k : ReducedZ n) : pin n *ᵥ Jacobi.z k = castH (pinIndex n k) := by
  funext x
  by_cases hx : x = 0
  · rw [hx,pin_origin,castH,(pinIndex n k).property,Int.cast_zero]
  change (pin n *ᵥ Jacobi.z k) (Subtype.val (⟨x,hx⟩:Hole n)) =
    ((fillZ k).val (Subtype.val (⟨x,hx⟩:Hole n)):ℝ)
  rw [pin_at,fillZ_at]
  rfl

def opposite (k : ReducedZ n) : NeutralZ n :=
  let h := (fillZ k).val
  ⟨fun x => (if x = 0 then ∑ y, h y else 0) - h x,by
    rw [sum_sub_distrib]; simp⟩

theorem opposite_at (k : ReducedZ n) (i : Hole n) : (opposite k).val i.val = -k i := by
  simp [opposite,i.property,fillZ_at]

theorem neutral_unique {R : Type} [AddCommGroup R] {f g : Site n → R}
    (hf : ∑ x, f x = 0) (hg : ∑ x, g x = 0) (h : ∀ i : Hole n, f i.val = g i.val) :
    f = g := by
  have he : ∑ x ∈ univ.erase (0:Site n), f x = ∑ x ∈ univ.erase (0:Site n), g x :=
    sum_congr rfl fun x hx => h ⟨x,(mem_erase.mp hx).1⟩
  funext x
  by_cases hx : x = 0
  · rw [← add_sum_erase _ _ (mem_univ (0:Site n)),he] at hf
    rw [← add_sum_erase _ _ (mem_univ (0:Site n))] at hg
    rw [hx]
    exact add_right_cancel (hf.trans hg.symm)
  exact h ⟨x,hx⟩

def dualIndex (n : ℕ) : ReducedZ n ≃ NeutralZ n where
  toFun := opposite
  invFun m i := -m.val i.val
  left_inv k := funext fun i => by simp only [opposite_at,neg_neg]
  right_inv m := by
    apply Subtype.ext
    exact neutral_unique (opposite _).property m.property (fun i => by simp only [opposite_at,neg_neg])

def chargeZ (m : NeutralZ n) := Jacobi.z m.val

theorem charge_neutral (m : NeutralZ n) : ∑ x, chargeZ m x = 0 := by
  simp [chargeZ,Jacobi.z,← Int.cast_sum,m.property]

theorem neutral_cast (k : ReducedZ n) :
    neutral n *ᵥ Jacobi.z k = -chargeZ (dualIndex n k) := by
  refine neutral_unique (no_mass _) ?_ fun i => ?_
  · simp [sum_neg_distrib,charge_neutral]
  rw [neutral_at,Pi.neg_apply]
  change (k i:ℝ) = -((opposite k).val i.val:ℝ)
  rw [opposite_at,Int.cast_neg,neg_neg]

end Height
end Plaquette
