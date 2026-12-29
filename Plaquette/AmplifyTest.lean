module

public import Plaquette.Rotated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Linear allowance not used up by changing scales pays the Taylor powers, including unbounded currents. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def reserve (M h : ℝ) (k : ℕ) (I : Flow n) (p q : ℝ) :=
  (M * Real.exp 1) * credit (reg n k) I * Real.exp (h*(p+q)/2)

theorem reserve_large (H : Guard s h k X T M) (hl : 0 ≤ h) (I : Flow n)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    M * Real.exp 1 ≤ reserve M h k I p q := by
  have hm := H.nonneg
  unfold reserve
  exact (le_mul_of_one_le_right (by positivity) (credit_one k I)).trans
    (le_mul_of_one_le_right (by have := credit_pos (reg n k) I; positivity)
      (Real.one_le_exp_iff.mpr (by positivity)))

theorem reserve_value (g : Zoom n j k b) (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o)
    (H : Guard s h k X T M) (hl : 0 ≤ h) :
    ‖T z‖ ≤ reserve M h k I p q := by
  obtain ⟨dx,dy⟩ := d.centered hX
  have hx := (first_budget g dx).put hX.root (b:=margin k) (by have := g.packed; omega)
  have hy := (first_budget g dy).put hX.root (b:=margin k) (by have := g.packed; omega)
  have he := d.next g.scale_lt.le
  have hi : Paid s k X z 0 I η (outlay p q/b) (outlay p q/b) :=
    ⟨d.write,d.total,he.inside,hx,hy.lower (by decide)⟩
  have hp := d.nonneg
  have hm := H.nonneg
  have hv : h * (outlay p q/b + outlay p q/b) ≤ h*(p+q)/2 := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hl
    rw [← add_div,div_le_iff₀ g.pos,outlay]
    linarith only [hp.1,hp.2,mul_le_mul_of_nonneg_right g.large (add_nonneg hp.1 hp.2)]
  refine (H.le hi).trans ?_
  rw [reserve,chargeFee,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hm (Real.one_le_exp_iff.mpr zero_le_one)) (credit_pos ..).le)
    (Real.exp_le_exp.mpr hv) (Real.exp_pos _).le
    (by have := credit_pos (reg n k) I; positivity)

theorem barrier_lower (g : Zoom n j k b) (hp : 0 ≤ p) : 1/b ≤ barrier p b := by
  unfold barrier
  exact div_le_div_of_nonneg_right (by linarith) g.pos.le

theorem barrier_upper (g : Zoom n j k b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    barrier (outlay p q) b ≤ 10^8 * (1+(p+q)) / b := by
  unfold barrier outlay
  exact div_le_div_of_nonneg_right (by linarith) g.pos.le

theorem pay_exp {x : ℝ} (_hx : 0 ≤ x) (hh : 0 < h) (hu : h ≤ 1) :
    (1+x) * Real.exp (h*x/6) ≤ 6/h*Real.exp (h*x/3) := by
  rw [show h*x/3=h*x/6+h*x/6 by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith [Real.add_one_le_exp (h*x/6)]

end Test
end Plaquette
