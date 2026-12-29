module

public import Plaquette.BankExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A complex field on every bond preserves electron number. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable (c : Cell P I E) (β : ℝ) (z : LinkField n)

def matrix (k : Option ℕ) := gen (localGen c k β n) (edgeGen c k β) 1 z

theorem at_sector (k : ℕ) : toAt k (matrix c β z none) = matrix c β z (some k) := by
  ext i j
  simp only [matrix,gen,toAt,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply]
  rfl

omit [Fintype P] [Fintype I] [Fintype E] in
theorem vanish {A : Op (Mode n P)} (h : Shift (charge (field (P:=P) (fun _ => (1:ℝ)))) A 0)
    {i j : Full (Mode n P)} (he : count i ≠ count j) : A i.val j.val = 0 := by
  by_contra hn
  have hv := sub_eq_zero.mp (h i.val j.val hn)
  simp only [charge,field,sum_const,nsmul_eq_mul,mul_one] at hv
  exact he (Nat.cast_injective (R:=ℝ) hv)

theorem conserved : Invariant (matrix c β z none) := by
  intro i j ne
  have hz : (∑ x : Site n, onsite c x) i.val j.val = 0 :=
    vanish (Shift.sum fun _ _ => onsite_shift c _ _) ne
  have hd (e : Bond n) : transfer c e i.val j.val = 0 :=
    vanish (by simpa using transfer_shift c (fun _ => (1:ℝ)) e) ne
  have hu (e : Bond n) : transfer c e j.val i.val = 0 :=
    vanish (by simpa using transfer_shift c (fun _ => (1:ℝ)) e) (Ne.symm ne)
  rw [matrix,gen,Matrix.add_apply,Matrix.sum_apply]
  simp only [localGen,edgeGen,block,Matrix.smul_apply,Matrix.submatrix_apply,
    Matrix.add_apply,Matrix.transpose_apply,liftR_apply,hz,hd,hu,smul_zero,
    Complex.ofReal_zero,add_zero,sum_const_zero]

end Bank
end Plaquette
