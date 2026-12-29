module

public import Plaquette.CableMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum over all segment subsets without multiplying the purely Gaussian error by the number of subsets. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads
variable {E I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]
  {A D : Finset E} {S : Finset (E × I)} {e : E}
  {F : Finset (E × I) → ℂ} {G B : E → ℂ}
  {ε δ : ℝ}

def tax (I : Type) [Fintype I] : ℝ := 1 / (Fintype.card I + (1:ℝ))

theorem positive (I : Type) [Fintype I] : 0 < tax I := by unfold tax;positivity

theorem tax_le (I : Type) [Fintype I] : (1 + tax I) ^ Fintype.card I ≤ 3 := by
  have hh : Fintype.card I * tax I ≤ 1 := by
    rw [tax,← mul_div_assoc,div_le_iff₀ (by positivity),mul_one,one_mul]
    linarith
  have hp := positive I
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (show 1 + tax I ≤ Real.exp (tax I) by rw [add_comm];exact Real.add_one_le_exp _) _) ?_
  rw [← Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr hh).trans (by linarith only [Real.exp_one_lt_d9])

omit [DecidableEq E] [DecidableEq I] in
theorem tax_sum (I : Type) [Fintype I] (A : Finset E) :
    ∑ S ∈ (strip I A).powerset, tax I ^ S.card ≤ 3^A.card := by
  classical
  have hh := prod_one_add (strip I A) (f:=fun _ => tax I)
  simp only [prod_const,strip,card_product,card_univ,Nat.mul_comm A.card,pow_mul] at hh
  rw [strip,← hh]
  have := positive I
  exact pow_le_pow_left₀ (by positivity) (tax_le I) _

theorem cost (h : ∀ e, ‖G e‖ ≤ 1) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hw' : ∀ e, w e ≤ 1)
    (hb : ∀ e, ‖G e ^ Fintype.card I - B e‖ ≤ w e)
    (hf : ∀ S ⊆ strip I A, ‖fine G F S‖ ≤ ∏ p ∈ S, tax I * w p.1) :
    ‖correction B (fun D => F (strip I D)) A‖ ≤ ∏ e ∈ A, 3*w e := by
  rw [collapse G B F,prod_mul_distrib,prod_const]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (tax_sum I A) (prod_nonneg fun _ _ => hw _)))
  rw [sum_mul]
  refine sum_le_sum fun S hs => ?_
  have hh := hf S (mem_powerset.mp hs)
  rw [prod_mul_distrib,prod_const] at hh
  rw [norm_mul,norm_prod]
  refine le_trans (mul_le_mul_of_nonneg_right hh (prod_nonneg fun _ _ => norm_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mixture h hw hw' hb (mem_powerset.mp hs))
    (pow_nonneg (positive I).le _)

end Cable
end Plaquette
