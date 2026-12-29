module

public import Plaquette.FarCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Invariance at infinity under every finite displacement, by integer induction along the axes. -/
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

variable {G : Space n → Space n → ℝ}

def Flat (G : Space n → Space n → ℝ) (x z : Space n) :=
  Tendsto (fun y => G x y - G z y) cofinite (𝓝 0)

theorem Flat.refl (x : Space n) : Flat G x x := by
  unfold Flat; simp; exact tendsto_const_nhds

theorem Flat.symm {x y : Space n} (h : Flat G x y) : Flat G y x := by
  unfold Flat at *
  simpa only [neg_sub,neg_zero] using h.neg

theorem Flat.trans {x y z : Space n} (h : Flat G x y) (k : Flat G y z) : Flat G x z := by
  unfold Flat at *
  simpa only [add_zero,sub_add_sub_cancel] using h.add k

theorem Flat.axis (h : ∀ x j, Flat G x (up j x)) (j : Fin n) {x z : Space n}
    (he : ∀ i, i ≠ j → x i = z i) : Flat G x z := by
  let y (b : ℤ) (i : Fin n) := if i = j then b else x i
  have hx : y (x j) = x := by funext i; by_cases hi : i = j <;> simp [y,hi]
  have hz : y (z j) = z := by
    funext i
    by_cases hi : i = j
    · subst i; simp [y]
    simp [y,hi,he i hi]
  have hy (b : ℤ) : up j (y b) = y (b+1) := by
    funext i
    by_cases hi : i = j <;> simp [up,y,hi]
  have ht (b : ℤ) : Flat G x (y b) := by
    induction b using Int.inductionOn' (b:=x j) with
    | zero => rw [hx]; exact Flat.refl _
    | succ k _ ih => rw [← hy];exact ih.trans (h _ _)
    | pred k _ ih =>
      have hc := h (y (k-1)) j
      rw [hy,sub_add_cancel] at hc
      exact ih.trans hc.symm
  rw [← hz]; exact ht _

theorem Flat.all (h : ∀ x j, Flat G x (up j x)) (x y : Space n) : Flat G x y := by
  let z (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then y i else x i
  have he (s : Finset (Fin n)) : Flat G x (z s) := by
    induction s using Finset.induction with
    | empty =>
      have hh : z ∅ = x := by funext i; simp [z]
      rw [hh]; exact Flat.refl _
    | @insert a s ha ih =>
      refine ih.trans (Flat.axis h a ?_)
      intro i hi; simp [z,hi]
  simpa [z] using he univ

end Far
end Crystal
end Plaquette
