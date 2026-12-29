module

public import Plaquette.MarkDigit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Values at the corners of the cube are precisely diagonal conjugations of the signed electronic hopping matrices. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Net Tensor
variable {κ : Type} {n : ℕ} {p : κ → Site n → Bool} {f e : Bond n} {i j : κ}

def bit (a : Bool) : ℝ := if a then -1 else 1

theorem bit_sq (a : Bool) : bit a * bit a = 1 := by cases a <;> norm_num [bit]

theorem bit_xor (a b : Bool) : bit (xor a b) = bit a * bit b := by
  cases a <;> cases b <;> norm_num [bit]

def cz (p : κ → Site n → Bool) (t : Finset (Bond n)) (i : κ) :=
  ∏ e ∈ t, bit (double p e i)

theorem cz_sq (p : κ → Site n → Bool) (t : Finset (Bond n)) (i : κ) :
    cz p t i * cz p t i = 1 := by simp [cz,← prod_mul_distrib,bit_sq]

theorem cz_same {i j : κ} (h : p i = p j) (t : Finset (Bond n)) : cz p t i = cz p t j := by
  unfold cz double
  simp only [h]

theorem poly_corner (p : κ → Site n → Bool) (f : Bond n) (i j : κ)
    {A t : Finset (Bond n)} (ht : t ⊆ A) :
    poly p f i j A (setBits A t 0) = ↑(tag t f * (cz p t i * cz p t j) : ℝ) := by
  have hu : (∏ e ∈ t, bit (decide (e = f))) = tag t f := by
    by_cases hf : f ∈ t
    · rw [prod_eq_single_of_mem f hf (fun e _ he => by simp [he,bit])]
      simp [bit,tag,hf]
    rw [prod_eq_one (fun e he => by
      have hn : e ≠ f := by rintro rfl; contradiction
      simp [bit,hn])]
    simp [tag,hf]
  have hh : poly p f i j A (setBits A t 0) =
      ∏ e ∈ t, (bit (changes p e f i j) : ℂ) := by
    unfold poly
    refine (prod_subset ht ?_).symm.trans (prod_congr rfl ?_)
    · intro e he hn
      simp [setBits,hn,he]
    intro e he
    cases hx : changes p e f i j <;> norm_num [bit,setBits,ht he,he]
  rw [hh,← hu]
  simp only [changes,bit_xor,Complex.ofReal_mul,prod_mul_distrib,cz,Complex.ofReal_prod]

end Odd
end Plaquette
