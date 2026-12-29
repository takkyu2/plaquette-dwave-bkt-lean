module

public import Plaquette.PrismOdd
public import Plaquette.PrismLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Relative characters of the exact six- and eight-electron lines from the nonzero transition. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
include u

theorem character (s : Turn) (k : s.push (h U d μ t α) = h U d μ t α)
    (c : s.push (diagonal total) = diagonal total)
    (q : s.push pairD = -pairD) :
    ∃ r : ℝ, r*r = 1 ∧ ∀ a : Bool, s.pull (low x y a) = (r*ε a) • low x y a := by
  obtain ⟨r,hr,f⟩ := image u false false s k (by rw [c]; exact u.six.charge)
  obtain ⟨b,_,g⟩ := image u true true s k (by rw [c]; exact u.eight.charge)
  change s.pull x = r • x at f
  change s.pull y = b • y at g
  have h₁ := s.pull_dot y (s.push pairD *ᵥ x)
  rw [s.pull_act,g,f,mulVec_smul,smul_dotProduct,dotProduct_smul,q,neg_mulVec,
    dotProduct_neg,smul_eq_mul,smul_eq_mul,←mul_assoc] at h₁
  have h₂ : b*r = -1 := mul_right_cancel₀ (show y ⬝ᵥ (pairD *ᵥ x) ≠ 0 by
    linarith only [u.transition.1]) (by rw [h₁,neg_one_mul])
  have h₃ : b = -r := by
    calc
      b = b*r*r := by rw [mul_assoc,hr,mul_one]
      _ = -r := by rw [h₂,neg_one_mul]
  refine ⟨r,hr,fun a => ?_⟩
  cases a <;> simp [low,ε,f,g,h₃]

theorem spin_line : ∃ r : ℝ, r*r = 1 ∧
    ∀ a : Bool, spin.pull (low x y a) = (r*ε a) • low x y a :=
  character u spin (spin_H ..) (change_total ..) spin_D

theorem ref_line : ∃ r : ℝ, r*r = 1 ∧
    ∀ a : Bool, reflectA.pull (low x y a) = (r*ε a) • low x y a :=
  character u reflectA (reflect_H ..) (change_total ..) reflect_D

end Prism

end Seven
end Plaquette
