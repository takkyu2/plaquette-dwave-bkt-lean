module

public import Plaquette.ElmFilter
import Mathlib.Tactic.Positivity

/-! Selecting an eigenvector with strictly positive overlap with the d-wave probe. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Elm

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Sq J} {x y : J → ℝ} {e c : ℝ}

variable {P : (J → ℝ) → Prop}

theorem mode_in (h : A.IsSymm) (hp : Invariant A P) (hx : P x)
    (hn : 0 < x ⬝ᵥ x) (hv : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) :
    ∃ (e : ℝ) (v : J → ℝ), c ≤ e ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = e • v ∧
      0 < x ⬝ᵥ v ∧ P v := by
  obtain ⟨j,hj,hz⟩ := active h hn hv
  obtain ⟨y,hy,he,hk⟩ := trim h hp hx (level h j) univ
  have hy0 : 0 < y ⬝ᵥ y := by
    rw [dot h]
    refine sum_pos' (fun i _ => mul_self_nonneg _) ⟨j,mem_univ _,?_⟩
    rw [he j rfl]
    exact mul_self_pos.mpr hz
  have ha : A *ᵥ y = level h j • y := by
    apply inj h
    funext i
    rw [on_A]
    conv_rhs => rw [read,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    change _ = level h j * read h y i
    rcases eq_or_ne (level h i) (level h j) with hi|hi
    · rw [hi]
    rw [hk i (mem_univ _) hi,mul_zero,mul_zero]
  have ho : x ⬝ᵥ y = y ⬝ᵥ y := by
    rw [dot h x y,dot h y y]
    refine sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (level h i) (level h j) with hi|hi
    · rw [he i hi]
    rw [hk i (mem_univ _) hi,mul_zero,mul_zero]
  let s := Real.sqrt (y ⬝ᵥ y)
  have hs : 0 < s := Real.sqrt_pos.mpr hy0
  refine ⟨_,s⁻¹ • y,hj,?_,?_,?_,hp.scale hy _⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_inv,
      show s * s = y ⬝ᵥ y from Real.mul_self_sqrt hy0.le,inv_mul_cancel₀ hy0.ne']
  · rw [mulVec_smul,ha,smul_comm]
  rw [dotProduct_smul,smul_eq_mul,ho]
  exact mul_pos (inv_pos.mpr hs) hy0

end Elm
end Plaquette
