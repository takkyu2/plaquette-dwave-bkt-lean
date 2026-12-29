module

public import Plaquette.RushNumber
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Diagonal Gibbs weights, total number, and the quadratic bound near frequency zero. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

def diagonalWeight (H : CM κ) (i : κ) := ‖exp H i i‖

theorem diagonal_eq (h : H.IsHermitian) (i : κ) : exp H i i = ↑(diagonalWeight H i) := by
  obtain ⟨S,hs,he⟩ := root_op h
  have ha : exp H i i = ↑(∑ j, ‖S j i‖^2) := by
    rw [show exp H = Sᴴ * S by rw [hs,he],Matrix.mul_apply,Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply,mul_comm,← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  unfold diagonalWeight
  rw [ha,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

theorem massT_eq (h : H.IsHermitian) : massT H = ∑ i, diagonalWeight H i := by
  rw [massT,trace]
  simp only [diag_apply,diagonal_eq h,← Complex.ofReal_sum]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ∑ i, diagonalWeight H i from
    sum_nonneg fun _ _ => norm_nonneg _)]

variable {Y₀ : CM (Fock ι)}

def spread (Y : CM (Fock ι)) (u : ℝ) :=
  ∑ i : Fock ι, diagonalWeight Y i * ((i.card:ℝ)-u)^2

theorem rotate (h : Y₀.IsHermitian) (u t : ℝ) :
    (phase (-u*t) * eval Y₀ (tag _ t)).re =
      ∑ i : Fock ι, diagonalWeight Y₀ i * Real.cos (((i.card:ℝ)-u)*t) := by
  rw [eval_eq,trace,Finset.mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,tag,mul_diagonal,diagonal_eq h,mul_left_comm,← phase_add,
    show -u*t + i.card*t = (i.card-u)*t by ring]
  simp [phase,Complex.exp_re]

theorem near (h : Y₀.IsHermitian) (u t : ℝ) :
    massT Y₀ - t^2/2*spread Y₀ u ≤ ‖eval Y₀ (tag _ t)‖ := by
  have he := Complex.re_le_norm (phase (-u*t) * eval Y₀ (tag _ t))
  rw [rotate h,norm_mul,phase_norm,one_mul] at he
  refine le_trans ?_ he
  rw [massT_eq h,spread,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=(i.card-u)*t))
    (show 0 ≤ diagonalWeight Y₀ i from norm_nonneg _)
  linarith only [ha]


end Charge
end Plaquette
