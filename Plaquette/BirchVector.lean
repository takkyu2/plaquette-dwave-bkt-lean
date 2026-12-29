module

public import Plaquette.BirchDiff
public import Plaquette.ComplexBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real and imaginary coordinates of a complex eigenvector at a real matrix. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

def col (x : ι → ℝ) (i : ι) : ℂ := x i
def re (x : ι → ℂ) (i : ι) := (x i).re
def im (x : ι → ℂ) (i : ι) := (x i).im

omit [Fintype ι] in
theorem re_add (v w : ι → ℂ) : re (v+w) = re v + re w := by funext;simp [re]

omit [Fintype ι] in
theorem re_scale (a : ℝ) (v : ι → ℂ) : re ((a:ℂ) • v) = a • re v := by funext;simp [re]

omit [Fintype ι] in
theorem re_col (x : ι → ℝ) : re (col x) = x := by funext;simp [re,col]

omit [Fintype ι] in
theorem re_factor (u : ℂ) (x : ι → ℝ) :
    re (u • col x) = u.re • x := by funext;simp [re,col]

theorem re_apply (B : Sq ι) (v : ι → ℂ) :
    re (liftR B *ᵥ v) = B *ᵥ re v := by funext;simp [re,mulVec,dotProduct]

theorem im_apply (B : Sq ι) (v : ι → ℂ) :
    im (liftR B *ᵥ v) = B *ᵥ im v := by funext;simp [im,mulVec,dotProduct]

theorem apply_col (B : Sq ι) (x : ι → ℝ) :
    liftR B *ᵥ col x = col (B *ᵥ x) := by funext;simp [col,mulVec,dotProduct]

theorem pairing (x y : ι → ℝ) : col x ⬝ᵥ col y = ↑(x ⬝ᵥ y) := by simp [col,dotProduct]

structure Top (B : Sq ι) (x : ι → ℝ) (e : ℝ) : Prop where
  symm : B.IsSymm
  ne : x ⬝ᵥ x ≠ 0
  eig : B *ᵥ x = e • x
  order : ∀ y : ι → ℝ, y ≠ 0 → ∀ u : ℝ, B *ᵥ y = u • y → e ≤ u → e = u ∧ ∃ z : ℝ, y = z • x

theorem Top.line (h : Top B x e) (y : ι → ℝ) (hy : B *ᵥ y = e • y) :
    ∃ z : ℝ, y = z • x := by
  by_cases hn : y = 0
  · exact ⟨0,by rw [zero_smul,hn]⟩
  exact (h.order y hn e hy le_rfl).2

end Birch
end Plaquette
