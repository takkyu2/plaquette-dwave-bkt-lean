module

public import Plaquette.RoseControl
public import Plaquette.RoseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real moment test from electronic reflection and Hölder bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T] {r : T → T}
    {c : Bool → T → ℂ} {P D Z : ℝ}
open Crystal Canopy

variable {κ α : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H : α → Sq κ} {l : List α} {F : Grid n d × T → Duo κ α}
    {A : Pair T} {a : Fin n} {Y w : ℝ}


def layers (a : Fin n) (d : ℕ) (A : Pair T) : Planes (Grid n d × T) d :=
  fun i => line A (Layer.plane a i)

omit [Fintype T] [DecidableEq T] in
theorem diff_eq (a : Fin n) (A : Pair T) (i j : Cycle d) :
    layers a d A i - layers a d A j = line A (Layer.plane a i - Layer.plane a j) := by
  funext b x
  simp only [layers,line,Pi.sub_apply,mul_sub]

omit [Fintype T] [DecidableEq T] in
theorem few_eq (a : Fin n) (A : Pair T) (s : Finset (Cycle d)) :
    ∑ i ∈ s, grad (layers a d A) i = line A (Canopy.flow a s) := by
  funext b x
  simp only [grad,diff_eq,line,Canopy.flow,Finset.sum_apply,Finset.mul_sum]

def test (W : ∀ a b, Cut H l F r D a b) (hc : Flip r A) (hp : UniformBound H l F (tint A) P Z)
    (hv : Size (tint A) P D n d Y w) {B : ℝ} (h₂ : Real.exp 4 * Y^2 ≤ B)
    (h₄ : 4 * Real.exp 16 * Y^4 ≤ B) (hn : 2 ≤ n) (a : Fin n) :
    Test (obs H l F Z) (layers a d A) B w where
  weighs x p := 0 ≤ p ∧ Priced (tint A) P D Y x p
  positive h := h.1
  unit i := ⟨zero_le_one,fun b => real_ray _ _ _ (by rw [mul_one]; exact hv.plane_fits a hn i)⟩
  diff i j := by
    rw [diff_eq]
    exact ⟨hv.tiny.le,fun b => real_ray _ _ _ (hv.small_fits (Canopy.far a hn i j))⟩
  many s := by
    rw [few_eq]
    exact ⟨hv.tiny.le,fun b => real_ray _ _ _ (hv.small_fits (Canopy.flow_small a hn s))⟩
  two hx hy b e := (point W hc.twin hp hx.2 hy.2 b e).trans
    (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx.1 hy.1))
  four hx hy hz ht := (paired W hc.twin hp hx.2 hy.2 hz.2 ht.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄
      (mul_nonneg hx.1 hy.1)) (mul_nonneg hz.1 ht.1))

end Rose
end Surface
end Plaquette
