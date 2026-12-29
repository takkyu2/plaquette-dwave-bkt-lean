module

public import Plaquette.RoseTag
public import Plaquette.GroveFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The finite electronic trace as a real linear functional on insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {κ α : Type} [Fintype κ] [DecidableEq κ]
    {H : α → Sq κ} {l : List α} {F : I → Duo κ α} {Z : ℝ}


def obs (H : α → Sq κ) (l : List α) (F : I → Duo κ α) (Z : ℝ) : Form I :=
  form (Grove.moment H l F) Z

theorem read (A : Insert I) :
    obs H l F Z A = A (Grove.moment H l F) ∅ / Z := rfl

def cx {J : Type} (u : J → ℝ) (i : J) : ℂ := u i

theorem act_cx (u : Line I) (M : Book I) :
    cx (act u M) = Hedge.act (cx u) (cx M) := by
  funext s
  rw [Hedge.act_at]
  simp only [cx,act_at,Complex.ofReal_sum,Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [tag_at,Hedge.tag_at,cx,h]

theorem eval_two {A : Insert I} {C : ℝ} (hZ : 0 < Z)
    (h : ‖cx (A (Grove.moment H l F)) ∅‖ ≤ C * Z) :
    |obs H l F Z A| ≤ C := by
  rw [read,abs_div,abs_of_pos hZ,div_le_iff₀ hZ]
  simpa only [cx,Complex.norm_real,Real.norm_eq_abs] using h

end Rose
end Surface
end Plaquette
