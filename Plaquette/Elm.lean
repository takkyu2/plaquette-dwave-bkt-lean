module

public import Plaquette.PairDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Rayleigh bound in the cyclic space of the specified d-wave vector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Elm

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Sq J} {x y : J → ℝ} {e c : ℝ}

def read (h : A.IsSymm) (x : J → ℝ) := (Q h)ᵀ *ᵥ x

theorem back (h : A.IsSymm) (x : J → ℝ) : Q h *ᵥ read h x = x := by
  rw [read,mulVec_mulVec,unitR,one_mulVec]

theorem inj (h : A.IsSymm) : Function.Injective (read h) :=
  Function.LeftInverse.injective (back h)

theorem on_A (h : A.IsSymm) (x : J → ℝ) (i : J) :
    read h (A *ᵥ x) i = level h i * read h x i := by
  have hm : diagonal (level h) * (Q h)ᵀ = (Q h)ᵀ * A := by
    rw [← fourier_base h,fourier,act,transpose_transpose,mul_assoc,unitR,mul_one]
  rw [read,mulVec_mulVec,← hm,← mulVec_mulVec,mulVec_diagonal]
  rfl

theorem dot (h : A.IsSymm) (x y : J → ℝ) :
    x ⬝ᵥ y = ∑ i, read h x i * read h y i := by
  change _ = read h x ⬝ᵥ read h y
  conv_rhs => lhs; unfold read
  rw [← vecMul_transpose,← dotProduct_mulVec,transpose_transpose,back]

theorem active (h : A.IsSymm) (hx : 0 < x ⬝ᵥ x)
    (hv : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) :
    ∃ i, c ≤ level h i ∧ read h x i ≠ 0 := by
  by_contra! hn
  rw [dot h x x,dot h x (A *ᵥ x),Finset.mul_sum] at hv
  simp only [on_A] at hv
  have hnz : ∃ i, read h x i ≠ 0 := by
    by_contra! he
    rw [dot h x x] at hx
    simp [he] at hx
  obtain ⟨j,hj⟩ := hnz
  have lt (i : J) (hi : read h x i ≠ 0) :
      read h x i * (level h i * read h x i) < c * (read h x i * read h x i) := by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_right (lt_of_not_ge fun he => hi (hn i he))
      (mul_self_pos.mpr hi)
  refine hv.not_gt (sum_lt_sum ?_ ⟨j,mem_univ _,lt j hj⟩)
  intro i _
  rcases eq_or_ne (read h x i) 0 with he|he
  · simp [he]
  exact (lt i he).le

end Elm
end Plaquette
