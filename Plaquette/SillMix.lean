module

public import Plaquette.SillReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Symmetric part of the polydisc generator as a Hermitian electronic hopping deformation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Bank
namespace Alcove
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℕ}
    {K X Y : Sq (Full ι × Bool)}

open Charge.Ladder Net Square

def mixed (z w : ℂ) := (z + star w) / 2

theorem mixed_cost {z w : ℂ} {n : ℕ} {x : Site n} {s : Finset (Bond n)} {e : Bond n}
    (hz : ‖z-1‖ ≤ loss x s e) (hw : ‖w-1‖ ≤ loss x s e) :
    ‖mixed z w‖ ≤ 32768 := by
  have hh : loss x s e ≤ 16386 := by unfold loss;split <;> linarith [eps_le n]
  rw [mixed,norm_div]
  norm_num
  have ha := norm_add_le z (star w)
  rw [norm_star,Complex.star_def] at ha
  have h₁ := norm_sub_norm_le z 1
  have h₂ := norm_sub_norm_le w 1
  rw [norm_one] at h₁ h₂
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem edge_mix (A : Sq ι) (z w : ℂ) :
    dbl (mixed z w • liftR A + star (mixed z w) • liftR Aᵀ) =
      dbl (liftR (A + Aᵀ)) + twoWay A (z-1) (w-1) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [mixed,twoWay,symmPart,dbl,div_eq_mul_inv,Function.swap] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem dbl_coe (t : ℝ) (A : CM ι) : dbl ((t:ℂ) • A) = t • dbl A := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [dbl]

variable {n : ℕ} {P I E : Type} [DecidableEq P] [Fintype P] [Fintype I] [Fintype E]
  (c : Cell P I E) (β : ℝ) (w a : LinkField n)

def actual (w a : LinkField n) (e : Bond n) := mixed (w e * Complex.exp (a e))
  (w e * Complex.exp (-a e))

omit [Fintype ι] in
theorem copy_sum {α : Type} (s : Finset α) (A : α → CM (Fock ι)) :
    copy (∑ i ∈ s, A i) = ∑ i ∈ s, copy (A i) := by
  ext i j
  simp [copy,Matrix.sum_apply]

theorem real_full :
    realH (full c β (actual w a)) =
      (-β) • (dbl (liftR (block none (H c n))) + ∑ e, changeEdge c w a e) := by
  have he (A B : CM (Fock (Mode n P))) : copy (A+B) = copy A + copy B := rfl
  have hs (A : CM (Fock (Mode n P))) (z : ℂ) : copy (z • A) = z • copy A := rfl
  have hh (A : Op (Mode n P)) : copy (liftR A) = liftR (block none A) := rfl
  rw [realH,full,hs,dbl_coe,he,copy_sum,copy_sum,dbl_add,dbl_sum,dbl_sum]
  simp only [he,hs,hh,actual,show ∀ A : Op (Mode n P), block none Aᵀ = (block none A)ᵀ from
    fun _ => rfl,edge_mix,sum_add_distrib,← add_assoc]
  rw [H,← hh,liftR_add,liftR_sum,liftR_sum,he,copy_sum,copy_sum,dbl_add,dbl_sum,dbl_sum]
  rfl

end Alcove
end Plaquette
