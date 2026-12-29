module

public import Plaquette.RushVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform lower variance and bounded first moment on a chemical interval. -/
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

variable [Fintype I] [Fintype E] (c : Cell P I E) (β : ℝ) (w : Bond n → ℝ)

def boundT (K : ℝ) := 64 * ceiling K ^ 4

theorem boundT_pos (K : ℝ) : 0 < boundT K := by
  have h : 0 < ceiling K := by linarith [(costs K).1]
  unfold boundT
  positivity

theorem weak_tail [Nonempty P] (hK : rate c β ≤ K) (ht : |t| ≤ Real.pi) :
    count (Mode n P) * t^2 * ‖eval (field c β w) (tag _ t)‖ ≤
      boundT K * massT (field c β w) := by
  have h := (field_load c β w).weaken hK
  have hf : Fast (field c β w) basic K :=
    ⟨basics _,field_herm ..,h.nn,h.speed,h.rate⟩
  have hh := hf.tail (tag_twist c β w t) (tag_charged t) ht 1
  simp [obs,variation] at hh
  exact hh.trans_eq (by unfold boundT;ring)

theorem uniform_var [Nonempty P] (hK : rate c β ≤ K)
    (hN : 2 * boundT K ≤ count (Mode n P)) :
    count (Mode n P) / (2 * boundT K) ≤ var (field c β w) := by
  rw [var,div_le_div_iff₀ (mul_pos (by norm_num) (boundT_pos K))
    (massT_pos (field_herm c β w)),mul_comm (spread ..)]
  exact spread_of_tail c β w (boundT_pos K) (fun _ => weak_tail c β w hK) hN _

variable {Y₀ : CM (Fock ι)}

theorem mean_range (h : Y₀.IsHermitian) : 0 ≤ mean Y₀ ∧ mean Y₀ ≤ count ι := by
  have hp := massT_pos h
  rw [mean,div_le_iff₀ hp,massT_eq h,mul_sum]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => norm_nonneg _)
  apply sum_le_sum
  intro i _
  rw [mul_comm (count ι)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ i :
    (i.card:ℝ) ≤ (Fintype.card ι:ℝ)) (norm_nonneg _)

end Charge
end Plaquette
