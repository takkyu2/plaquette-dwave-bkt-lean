module

public import Plaquette.MirrorPkt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A volume-independent bound on each complex dipole coefficient before converting the quadratic to test packets. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def second (o : Site n) (i j : Bool) (z : Tagged n) :=
  neutralOnly (fun w => moment o i w * moment o j w) z

def amplitude (P : Packet n) (o : Site n) (i j : Bool) := act P (second o i j)

def price2 (r h : ℝ) := (1000*r/h)^2

theorem moment_small (d : Paid s j X z 0 I η p q) (hX : SmallAt j X o)
    (ha : 4*area j+8 < side n) (i : Bool) :
    ‖moment o i z‖ ≤ 408*lengthR j*(p+q) := by
  obtain ⟨hx,hy⟩ := d.centered hX
  have h₁ := (hx.affine (lengthR_pos j) ha).1
  have h₂ := (hy.affine (lengthR_pos j) ha).1
  have hm (f : Face n) : |dipole o f i| ≤ amount (dipole o f) :=
    single_le_sum (f:=fun i => |dipole o f i|) (fun _ _ => abs_nonneg _) (mem_univ _)
  rw [d.write,moment_tag]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add ((hm _).trans h₁) ((hm _).trans h₂)).trans_eq (by unfold outlay; ring)

theorem quadratic_pay {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hh : 0 < h) :
    (408*r*x)^2 ≤ price2 r h * Real.exp (h*x) := by
  have ht : x ≤ 2/h*Real.exp (h*x/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith [Real.add_one_le_exp (h*x/2)]
  have he : 408*r*x ≤ 1000*r/h*Real.exp (h*x/2) := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    field_simp
    linarith
  refine (pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,price2]
  norm_num; left; ring

theorem second_guard (s : ℝ) (hj : j ≤ k) (hh : 0 < h) (hX : SmallAt j X o)
    (ha : 4*area j+8 < side n) (i t : Bool) :
    Guard s h j X (fun z => cook (part n j k) z * second o i t z) (price2 (lengthR j) h) := by
  refine ⟨(cook_regular _).mul ((moment_regular o i).mul (moment_regular o t)).neutralOnly,
    sq_nonneg _,?_⟩
  intro z m I η p q d
  have hc : ‖cook (part n j k) z‖ ≤ credit (reg n j) I := by
    rw [d.write,cook_eq (part_symm ..)]
    exact (le_mul_of_one_le_right (norm_nonneg _) (credit_one k I)).trans (advance_le hj I η)
  rw [norm_mul]
  refine le_trans (b:=credit (reg n j) I * (price2 (lengthR j) h * Real.exp (h*(p+q))))
    (mul_le_mul hc ?_ (norm_nonneg _) (credit_pos ..).le) (le_of_eq (by rw [chargeFee]; ring))
  have he : z.1 = m := by rw [d.write]; rfl
  by_cases hm : m = 0
  · cases hm
    rw [second,neutralOnly,ite_eq_left he,norm_mul]
    have hr := lengthR_pos j
    have hp := add_nonneg d.nonneg.1 d.nonneg.2
    refine (mul_le_mul (moment_small d hX ha _) (moment_small d hX ha _)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← sq]
    exact quadratic_pay hp hr hh
  rw [second,neutralOnly,ite_eq_right (he ▸ hm : z.1 ≠ 0),norm_zero]
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem Bound.amplitude_le {P : Packet n} (d : Bound s h j X P N) (hj : j ≤ k) (hh : 0 < h)
    (hX : SmallAt j X o) (ha : 4*area j+8 < side n) (i t : Bool) :
    ‖amplitude (Test.evolve (part n j k) P) o i t‖ ≤ price2 (lengthR j) h * N := by
  rw [amplitude,evolve_test]
  exact d.cost (second_guard s hj hh hX ha i t)

end Test
end Plaquette
