module

public import Plaquette.FarCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A finite family of parallel mirrors with distinct images of a fixed unit bond. -/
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

variable {a j : Fin n} {b : ℤ} {x y : Space n} {R : ℕ}

theorem oppose (hh : b ≤ x a) :
    ∀ᶠ d in atTop, Opposed a (b:Cycle d) (atomAt (embed d x))
      (atomAt (embed d (flip a b x))) := by
  let r := (x a-b).toNat
  have hr : (r:ℤ) = x a-b := Int.toNat_of_nonneg (by omega)
  filter_upwards [eventually_ge_atTop r] with d hd
  let t : Crystal.Slice a d := fun i => embed d x i.val
  let k : Fin (d+1) := ⟨r,by omega⟩
  have he : cells a (b:Cycle d) false (k,t) = embed d x := by
    funext i
    by_cases hi : i = a
    · subst i
      change cell a (ahead (b:Cycle d) k) t a = _
      rw [cell_ax,ahead,show k.val = r from rfl,← Int.cast_natCast,hr,Int.cast_sub,embed]
      abel
    exact cell_idx _ _ _ hi
  have hf : cells a (b:Cycle d) true (k,t) = embed d (flip a b x) := by
    funext i
    by_cases hi : i = a
    · subst i
      change cell a (Crystal.back (b:Cycle d) k) t a = _
      rw [cell_ax,Crystal.back,show k.val = r from rfl,← Int.cast_natCast,hr,Int.cast_sub,
        embed,flip,ite_eq_left rfl]
      push_cast; ring
    rw [embed,flip,ite_eq_right hi]
    exact cell_idx _ _ _ hi
  rw [← he,← hf]; exact opposite a _ _

theorem oppose_back (hh : x a < b) :
    ∀ᶠ d in atTop, Opposed a (b:Cycle d) (atomAt (embed d (flip a b x))) (atomAt (embed d x)) := by
  have he : b ≤ flip a b x a := by rw [flip,ite_eq_left rfl];omega
  simpa only [flip_flip] using oppose he

theorem separate (a : Fin n) {m : Fin R → ℤ} (hm : Function.Injective m) (x : Space n) :
    ∀ᶠ d in atTop, Function.Injective (fun i => embed d (flip a (m i) x)) := by
  apply eventually_injective
  intro i k h
  have he := congrFun h a
  simp only [flip,ite_true] at he
  exact hm (by omega)

theorem parallel (a j : Fin n) (m : Fin R → ℤ) (x : Space n) (d : ℕ) :
    Parallel j (fun i => embed d (flip a (m i) x))
      (fun i => embed d (flip a (m i) (up j x))) := by
  by_cases h : a = j
  · right; intro i
    have ht := flip_up a j (m i) x
    rw [ite_eq_left h] at ht
    exact (congrArg (embed d) ht).symm.trans (up_embed _ _ _)
  left; intro i
  have ht := flip_up a j (m i) x
  rw [ite_eq_right h] at ht
  exact (congrArg (embed d) ht).trans (up_embed _ _ _)

def Between (a : Fin n) (b : ℤ) (x z y : Space n) :=
  (b ≤ x a ∧ b ≤ z a ∧ y a < b) ∨ (x a < b ∧ z a < b ∧ b ≤ y a)

theorem mirrors (h : x a + R + 2 ≤ y a ∨ y a + R + 2 ≤ x a) (j : Fin n) :
    ∃ m : Fin R → ℤ, Function.Injective m ∧ ∀ i, Between a (m i) x (up j x) y := by
  rcases h with h|h
  · refine ⟨fun i => x a + 2 + i.val,?_,fun i => Or.inr ?_⟩
    · intro i k he; dsimp only at he; apply Fin.ext; omega
    dsimp only [up]; split <;> omega
  refine ⟨fun i => x a - i.val,?_,fun i => Or.inl ?_⟩
  · intro i k he; dsimp only at he; apply Fin.ext; omega
  dsimp only [up]; split <;> omega

end Far
end Crystal
end Plaquette
