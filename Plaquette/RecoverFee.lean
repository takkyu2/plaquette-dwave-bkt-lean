module

public import Plaquette.PowerPay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Change of scale absorbs the full value of a Taylor remainder against the original weight. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

theorem transfer_fee (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1)
    (d : Paid s j X z 0 I η p q) (hm : 0 ≤ M) {a : ℕ} (ha : a ≤ 3) :
    ‖cook (part n j k) z‖ * (reserve M h k I p q * barrier (outlay p q) b ^ a) ≤
      M * Real.exp 1 * chargeFee h j I p q * token h b ^ a := by
  rw [d.write,cook_eq (part_symm ..),reserve,chargeFee]
  have hp := d.nonneg
  have ht := pay_power g hp.1 hp.2 hh hu ha
  calc
    _ = M * Real.exp 1 * ((‖heat (part n j k) (curl I) η‖ * credit (reg n k) I) *
              (Real.exp (h*(p+q)/2)*barrier (outlay p q) b ^ a)) := by ring
    _ ≤ M * Real.exp 1 * (credit (reg n j) I *
              (Real.exp (h*(p+q))*token h b ^ a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (advance_le g.scale_lt.le I η) ht
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg
          (barrier_pos g (show 0 ≤ outlay p q by unfold outlay; exact mul_nonneg (by norm_num) (add_nonneg hp.1 hp.2))).le _))
        (credit_pos ..).le) (by positivity)
    _ = _ := by ring

theorem InDisk.weaken {P : ℂ → ℂ} {r : ℝ} (h : InDisk P r M) (he : M ≤ N) : InDisk P r N :=
  ⟨h.1,fun z hz => (h.2 z hz).trans he⟩

def slopeAt (T : Tagged n → ℂ) (z : Tagged n) := lin (neutralPart T) z.2
def coreAt (T : Tagged n → ℂ) (z : Tagged n) := curve (neutralPart T) z.2
def leading (o : Site n) (x y : Face n) := pack (headAt o x) (headAt o y)

theorem difference_fee (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1)
    (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o) (H : Guard s h k X T M) :
    ‖cook (part n j k) z * (T z-T 0)‖ ≤
      2*(M * Real.exp 1 * chargeFee h j I p q * token h b) := by
  have hf := transfer_fee g hh hu d H.nonneg (a:=1) (by decide)
  rw [pow_one,pow_one] at hf
  have hl := reserve_large H hh.le I d.nonneg.1 d.nonneg.2
  obtain ⟨dx,dy⟩ := d.centered hX
  have hb := (original_disk g hX.root H hh.le hu dx dy).weaken hl
  have hp := barrier_pos g (dx.nonneg (lengthR_pos j))
  have he := reserve_value g d hX H hh.le
  have ht : ‖T z - T 0‖ ≤ 2*reserve M h k I p q*barrier (outlay p q) b := by
    rw [d.write] at he ⊢
    exact change_price (T:=neutralPart T) (x:=pack (curl I) η) hp hb he
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
  linarith only [hf]

theorem mixed_fee (g : Zoom n j k b) (hh : 0 < h) (hu : h ≤ 1)
    (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o) (H : Guard s h k X T M) :
    ‖coreAt T z - curve (neutralPart T) (leading o (curl I) η)‖ ≤
      2*reserve M h k I p q*barrier (outlay p q) b ^3 := by
  have hl := reserve_large H hh.le I d.nonneg.1 d.nonneg.2
  obtain ⟨dx,dy⟩ := d.centered hX
  obtain ⟨hp,hm⟩ := both_disks g hX.root H hh.le hu dx dy
  have hb := dx.nonneg (lengthR_pos j)
  have ha := barrier_pos g hb
  rw [d.write]
  refine (mixed_price (T:=neutralPart T) H.origin ha g.pos
    (hp.weaken hl) (hm.weaken hl)).trans ?_
  have hr := H.nonneg
  have hv : 0 ≤ reserve M h k I p q := le_trans (by positivity) hl
  rw [div_eq_mul_one_div,show (barrier (outlay p q) b)^3 =
      (barrier (outlay p q) b)^2*barrier (outlay p q) b by ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (barrier_lower g hb) (by positivity)

end Test
end Plaquette
