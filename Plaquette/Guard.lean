module

public import Plaquette.Records
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Dual norm on continuation tests. The reference scale may change, and a test may be frozen at one specified charge. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}

def apart (j : ℕ) := 500*spanR j

structure Guard (s h : ℝ) (j : ℕ) (X : Label n) (T : Tagged n → ℂ) (M : ℝ) : Prop where
  regular : Regular T
  nonneg : 0 ≤ M
  le : ∀ ⦃z m I η p q⦄, Paid s j X z m I η p q → ‖T z‖ ≤ M * chargeFee h j I p q

variable {T T' : Tagged n → ℂ}

theorem Guard.atom (H : Guard s h j X T M) : ‖T 0‖ ≤ M := by
  simpa only [fee_zero,mul_one] using H.le (Paid.zero s j X)

theorem Guard.origin (H : Guard s h j X T M) : Entire (fun z => T (0,z)) := H.regular 0

theorem Guard.smaller (H : Guard s h j Y T M) (he : X ⊆ Y) : Guard s h j X T M :=
  ⟨H.regular,H.nonneg,fun _ _ _ _ _ _ b => H.le (b.enlarge he)⟩

theorem Guard.extend (H : Guard s h k X T M) (hj : j ≤ k) :
    Guard s h j X (fun z => cook (part n j k) z * T z) M := by
  refine ⟨(cook_regular _).mul H.regular,H.nonneg,?_⟩
  intro z m I η p q b
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (H.le (b.next hj)) (norm_nonneg _)).trans ?_
  rw [b.write,cook_eq (part_symm ..),chargeFee,chargeFee,mul_left_comm,← mul_assoc
    (‖heat _ _ _‖)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (advance_le hj I η) (Real.exp_pos _).le) H.nonneg

theorem fee_mul (b : Paid s j X z m I η p q) (c : Paid s j Y w l J ξ u v)
    (hf : Far (apart j) X Y) :
    chargeFee h j (I+J) (p+u) (q+v) = chargeFee h j I p q * chargeFee h j J u v := by
  have ha : margin j+margin j+12*spanR j+2 ≤ apart j := by
    unfold margin apart
    have := span_pos j
    omega
  rw [chargeFee,chargeFee,chargeFee,hf.credit b.inside c.inside (reg_local ..) (reg_symm ..) ha,
    add_add_add_comm p u q v,mul_add,Real.exp_add,mul_mul_mul_comm]

theorem Guard.freeze (H : Guard s h j (X∪Y) T M) (hf : Far (apart j) X Y)
    (c : Paid s j Y w l J ξ u v) :
    Guard s h j X (fun z => T (z+w)) (M*chargeFee h j J u v) := by
  refine ⟨H.regular.shift w,mul_nonneg H.nonneg (fee_pos ..).le,?_⟩
  intro z m I η p q b
  have hd := H.le ((b.enlarge (show X ⊆ X∪Y from subset_union_left)).plus
    (c.enlarge subset_union_right))
  rw [fee_mul b c hf,← mul_assoc,mul_right_comm] at hd
  exact hd

def finish (j : ℕ) (z : Tagged n) :=
  if z.1 = 0 then cook (stock n j) z else 0

theorem finish_regular (n j : ℕ) : Regular (finish (n:=n) j) := by
  intro m
  by_cases h : m = 0
  · simpa only [finish,ite_eq_left h] using (cook_regular (stock n j)) m
  simp only [finish,ite_eq_right h]
  exact fun _ => analyticAt_const

theorem final_guard (s : ℝ) (hh : 0 ≤ h) (j : ℕ) (X : Label n) :
    Guard s h j X (finish j) 1 := by
  refine ⟨finish_regular n j,zero_le_one,?_⟩
  intro z m I η p q b
  rw [one_mul,b.write,finish,cook_eq (stock_symm ..)]
  split
  · rename_i hm
    have he : m = 0 := hm
    have hc := b.total
    rw [he,Int.cast_zero,mul_zero] at hc
    exact (heat_end j I hc).trans (b.fee hh)
  rw [norm_zero]
  exact (fee_pos ..).le

end Test
end Plaquette
