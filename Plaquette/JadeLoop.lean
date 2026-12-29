module

public import Plaquette.VeilPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A real, signed polymer perturbation is positive under a uniform marked-edge budget. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

def paid (A : Part n) := fee (fun _ => Seed.Coat.leak) A
def limit (A : Part n) := ∏ _ ∈ A, Real.exp 1

theorem paid_pos (A : Part n) : 0 < paid A := fee_pos ..
theorem limit_pos (A : Part n) : 0 < limit A := prod_pos fun _ _ => Real.exp_pos _

theorem charge (h : A ⊆ S) :
    paid S ≤ limit A * paid (exterior (near n) S A) := by
  have hh := fee_fringe (G:=near n) (r:=fun _ => 1) (d:=fun _ => Seed.Coat.leak)
    (fun _ _ => Seed.Coat.leak_pos.le) (fun x _ => incidence x) (h.trans (subset_univ S))
  have hp : paid (fringe (near n) S A) ≤ limit A := by
    refine le_trans ?_ hh
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Seed.Coat.leak_pos.le)
    intro q hq
    exact mem_fringe.mpr ⟨mem_univ _,(mem_fringe.mp hq).2⟩
  rw [exterior_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (paid_pos _).le)
  unfold paid Polymer.fee
  rw [← Real.exp_add,← mul_add,add_comm (∑ _ ∈ fringe (near n) S A, Seed.Coat.leak),
    sum_sdiff (show fringe (near n) S A ⊆ S from filter_subset _ _)]

theorem charged (hx : e ∈ S) :
    paid (S.erase e) ≤ (1-2*Seed.Coat.leak)*paid S := by
  have hh : paid S = Real.exp (4 * Seed.Coat.leak) * paid (S.erase e) := by
    unfold paid Polymer.fee
    rw [← Real.exp_add,← mul_add,add_sum_erase S (fun _ => Seed.Coat.leak) hx]
  rw [hh,← mul_assoc]
  apply le_mul_of_one_le_left (paid_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (by norm_num [Seed.Coat.leak] : 0 ≤ 1-2*Seed.Coat.leak))
  norm_num [Seed.Coat.leak]

def Gentle (n : ℕ) (f : Part n → ℝ) :=
  Factor (near n) univ f ∧ ∀ A, |f A| * limit A ^ 2 ≤ Seed.Coat.leak ^ A.card

variable {f : Part n → ℝ}
theorem Gentle.pay (h : Gentle n f) (e : Bond n) (S : Part n) :
    ∑ A ∈ pinned (near n) S e, |f A| * limit A ≤ 2*Seed.Coat.leak := by
  have hh := flat_law (near n) (D:=univ) (d:=fun _ => Seed.Coat.leak)
    (fun _ _ => Seed.Coat.leak_pos.le)
  refine le_trans ?_ (hh.paid (r:=fun _ => 1) (fun _ _ => Seed.Coat.leak_pos.le)
    (fun x _ => incidence x) (mem_univ e))
  have hs : pinned (near n) S e ⊆ pinned (near n) univ e :=
    fun A hA => mem_pinned.mpr ⟨subset_univ _,(mem_pinned.mp hA).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun A _ _ =>
    mul_nonneg (abs_nonneg _) (limit_pos _).le)).trans (sum_le_sum fun A _ => ?_)
  change _ ≤ Polymer.flat (fun _ => Seed.Coat.leak) A / limit A
  rw [le_div_iff₀ (limit_pos A),mul_assoc,← sq,Polymer.flat,prod_const]
  exact h.2 A

end Angular
end Plaquette
