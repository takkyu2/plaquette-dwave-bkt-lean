module

public import Plaquette.PairModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A contraction by three powers after removing the scalar and quadratic moments. The skipped linear response cancels exactly by reversal. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def lossThree (b s h : ℝ) := 10*Real.exp 1*token h b ^3 + damp s
def reduced (o : Site n) (T : Tagged n → ℂ) (z : Tagged n) :=
  T z - neutralOnly (fun w => T 0+slopeAt T w+response o T w) z

theorem reduced_regular (H : Regular T) (o : Site n) : Regular (reduced o T) :=
  H.sub (((Regular.const n (T 0)).add (slope_regular T)).add (response_regular o T)).neutralOnly

theorem three_guard (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1) (hs : 0 < s)
    (hX : SmallAt j X o) (H : Guard s h k X T M) :
    Guard s h j X (fun z => cook (part n j k) z * reduced o T z) (M*lossThree b s h) := by
  have ht := token_pos hh g.pos
  have hm := H.nonneg
  refine ⟨(cook_regular _).mul (reduced_regular H.regular o),
    mul_nonneg hm (by unfold lossThree; have := damp_pos s; positivity),?_⟩
  intro z m I η p q d
  have hv := fee_pos h j I p q
  by_cases hc : m = 0
  · subst m
    have hz : z.1 = 0 := by rw [d.write]; rfl
    rw [reduced,neutralOnly,ite_eq_left hz,← sub_sub,← sub_sub]
    exact (neutral_remainder g hh hu d hX H).trans
      ((show 10*(M * Real.exp 1 * chargeFee h j I p q * token h b ^3) =
         M*(10*Real.exp 1*token h b ^3)*chargeFee h j I p q by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (damp_pos s).le) hm) hv.le))
  have hz : z.1 ≠ 0 := by rw [d.write]; exact hc
  rw [reduced,neutralOnly,ite_eq_right hz,sub_zero]
  exact (test_nonzero g hs d hX hc H).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (show 0 ≤ 10*Real.exp 1*token h b ^3 by positivity)) hm) hv.le)

end Test
end Plaquette
