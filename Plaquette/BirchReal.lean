module

public import Plaquette.BirchVector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Eliminate the second variation of the ket by pairing with the unperturbed eigenvector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

theorem Top.complex (h : Top B x e) : Simple (liftR B) (col x) e where
  symm := by ext i j; simp [show B j i = B i j from congrFun (congrFun h.symm.eq i) j]
  norm := by rw [pairing];exact_mod_cast h.ne
  eig := by rw [apply_col,h.eig]; funext; simp [col]
  line := by
    intro y hy
    have hr := congrArg re hy
    rw [re_apply,re_scale] at hr
    have hi := congrArg im hy
    rw [im_apply,show im ((e:ℂ) • y) = e • im y by funext;simp [im]] at hi
    obtain ⟨a,ha⟩ := h.line _ hr
    obtain ⟨b,hb⟩ := h.line _ hi
    refine ⟨(a:ℂ)+b*Complex.I,?_⟩
    funext j
    apply Complex.ext
    · simpa [re,col] using congrFun ha j
    simpa [im,col] using congrFun hb j

variable {A : ℂ → CM ι} {u : ℂ → ℂ} {v : ℂ → ι → ℂ}

theorem Branch.real_equations (h : Branch A (col x) e u v)
    (hr : ∀ t, (A t)ᵀ = A (-t)) (hB : Top B x e)
    (ha : ∀ i j, Jet (fun t => A t i j) (liftR B i j) (liftR C i j) (liftR D i j)) :
    ∃ y : ι → ℝ, B *ᵥ y + C *ᵥ x = e • y ∧
      2 * (x ⬝ᵥ C *ᵥ y) + x ⬝ᵥ D *ᵥ x = (deriv (deriv u) 0).re * (x ⬝ᵥ x) := by
  obtain ⟨y,z,hy,hz⟩ := h.second ha (h.first_zero hB.complex.norm hr)
  have h₁ := congrArg re hy
  simp only [re_add,re_apply,re_col,re_scale] at h₁
  refine ⟨re y,(add_comm ..).trans h₁,?_⟩
  have h₂ := congrArg re hz
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num] at h₂
  rw [re_add,re_add,re_apply,re_col,re_scale,re_apply,re_apply,re_add,re_factor,re_scale] at h₂
  have hh := congrArg (fun w => x ⬝ᵥ w) h₂
  have hd : x ⬝ᵥ B *ᵥ re z = e * (x ⬝ᵥ re z) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hB.symm.eq,hB.eig,smul_dotProduct,smul_eq_mul]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hd] at hh
  linarith only [hh]

end Birch
end Plaquette
