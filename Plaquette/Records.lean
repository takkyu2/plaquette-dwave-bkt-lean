module

public import Plaquette.RegTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two witnesses for each real charge. The current records its Gaussian cost, and the derivative decomposition pays only a linear price. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}

def margin (j : ℕ) := 100*spanR j
def lengthR (j : ℕ) := (spanR j:ℝ)

theorem lengthR_pos (j : ℕ) : 0 < lengthR j := by unfold lengthR; exact_mod_cast span_pos j
theorem lengthR_le (hj : j ≤ k) : lengthR j ≤ lengthR k := by
  unfold lengthR; exact_mod_cast span_mono hj

def chargeFee (h : ℝ) (j : ℕ) (I : Flow n) (p q : ℝ) :=
  credit (reg n j) I * Real.exp (h*(p+q))

theorem fee_pos (h : ℝ) (j : ℕ) (I : Flow n) (p q : ℝ) : 0 < chargeFee h j I p q :=
  mul_pos (credit_pos ..) (Real.exp_pos _)

structure Paid (s : ℝ) (j : ℕ) (X : Label n) (z : Tagged n)
    (m : ℤ) (I : Flow n) (η : Face n) (p q : ℝ) : Prop where
  write : z = tag m (curl I) η
  total : ∑ t, η t = 2*Real.pi*s*(m:ℝ)
  inside : Reaches X (margin j) I
  realPart : AtScale X (margin j) (lengthR j) 1 (curl I) p
  imagPart : AtScale X (margin j) (lengthR j) 0 η q

variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}

theorem Paid.nonneg (b : Paid s j X z m I η p q) : 0 ≤ p ∧ 0 ≤ q :=
  ⟨b.realPart.nonneg (lengthR_pos _),b.imagPart.nonneg (lengthR_pos _)⟩

theorem Paid.fee (b : Paid s j X z m I η p q) (hh : 0 ≤ h) :
    credit (reg n j) I ≤ chargeFee h j I p q :=
  le_mul_of_one_le_right (credit_pos ..).le
    (Real.one_le_exp_iff.mpr (mul_nonneg hh (add_nonneg b.nonneg.1 b.nonneg.2)))

theorem Paid.enlarge (b : Paid s j X z m I η p q) (hxy : X ⊆ Y) :
    Paid s j Y z m I η p q :=
  ⟨b.write,b.total,fun i => (b.inside i).mono le_rfl hxy,
    b.realPart.mono hxy le_rfl le_rfl,b.imagPart.mono hxy le_rfl le_rfl⟩

theorem Paid.next (b : Paid s j X z m I η p q) (hj : j ≤ k) :
    Paid s k X z m I η p q := by
  have hm : margin j ≤ margin k := Nat.mul_le_mul_left _ (span_mono hj)
  have hr := lengthR_pos j
  have hs := lengthR_pos k
  have he := lengthR_le hj
  refine ⟨b.write,b.total,fun i => (b.inside i).mono hm (Finset.Subset.refl _),
    ?_,?_⟩
  · exact ((b.realPart.rescale hr he).raise (mul_le_of_le_one_left b.nonneg.1
      ((div_le_one hs).mpr he))).mono (Finset.Subset.refl _) hm le_rfl
  have hh := b.imagPart.change hr he
  rw [pow_zero,one_mul] at hh
  exact hh.mono (Finset.Subset.refl _) hm le_rfl

theorem Paid.plus (b : Paid s j X z m I η p q) (c : Paid s j X w l J ξ u v) :
    Paid s j X (z+w) (m+l) (I+J) (η+ξ) (p+u) (q+v) := by
  refine ⟨by rw [b.write,c.write,curl_add,tag_add],?_,b.inside.add c.inside,
    by rw [curl_add]; exact b.realPart.add c.realPart,b.imagPart.add c.imagPart⟩
  simp only [Pi.add_apply,sum_add_distrib,b.total,c.total,Int.cast_add,mul_add]

theorem Paid.zero (s : ℝ) (j : ℕ) (X : Label n) :
    Paid s j X 0 0 0 0 0 0 := by
  have h : curl (0:Flow n) = 0 := by simp [curl]
  exact ⟨by rw [h,tag_zero],by simp,fun _ _ hx => absurd rfl hx,
    by rw [h]; exact .null,.null⟩

theorem fee_zero (h : ℝ) (j : ℕ) :
    chargeFee h j (0:Flow n) 0 0 = 1 := by
  simp [chargeFee,credit,balance,zero_edge]

end Test
end Plaquette
