module

public import Plaquette.RecoverFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Neutral Taylor contraction by three powers of the magnification. Odd terms can be cancelled inside the test without any choice of a representing measure. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

theorem third_fee (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1)
    (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o) (H : Guard s h k X T M) :
    ‖T z - T 0 - slopeAt T z - coreAt T z‖ ≤
      8*reserve M h k I p q*barrier (outlay p q) b ^3 := by
  have hl := reserve_large H hh.le I d.nonneg.1 d.nonneg.2
  obtain ⟨dx,dy⟩ := d.centered hX
  have hb := (original_disk g hX.root H hh.le hu dx dy).weaken hl
  have hp := barrier_pos g (dx.nonneg (lengthR_pos j))
  have he := reserve_value g d hX H hh.le
  rw [d.write] at he ⊢
  exact third_price (T:=neutralPart T) (x:=pack (curl I) η) H.origin hp hb he

def chargeLead (o : Site n) (z : Tagged n) :=
  leading o (fun i => (z.2 i).re) (fun i => (z.2 i).im)

theorem lead_tag (o : Site n) (m : ℤ) (x y : Face n) :
    chargeLead o (tag m x y) = leading o x y := by
  simp [chargeLead,tag,pack]

def response (o : Site n) (T : Tagged n → ℂ) (z : Tagged n) :=
  curve (neutralPart T) (chargeLead o z)

theorem neutral_remainder (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1)
    (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o) (H : Guard s h k X T M) :
    ‖cook (part n j k) z * (T z-T 0-slopeAt T z-response o T z)‖ ≤
      10*(M * Real.exp 1 * chargeFee h j I p q * token h b ^ 3) := by
  have he := third_fee g hh hu d hX H
  have ht := mixed_fee g hh hu d hX H
  have hs : response o T z = curve (neutralPart T) (leading o (curl I) η) := by
    rw [response,d.write,lead_tag]
  rw [← hs] at ht
  have hf := transfer_fee g hh hu d H.nonneg (a:=3) (by decide)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub _ (coreAt T z) _).trans (add_le_add he ht))
    (norm_nonneg _)).trans ?_
  linarith only [hf]

end Test
end Plaquette
