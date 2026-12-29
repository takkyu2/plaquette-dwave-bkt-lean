module

public import Plaquette.JadePin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Strict positivity of the reduced angular polynomial in every finite box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {f : Part n → ℝ}
theorem Gentle.safe (h : Gentle n f) (S : Part n) : Safe f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    constructor
    · rcases S.eq_empty_or_nonempty with h₁|⟨e,he⟩
      · rw [h₁,total_empty,h.1.unit];exact zero_lt_one
      have hp := (ih _ (erase_ssubset he)).1
      exact (mul_pos (by norm_num [Seed.Coat.leak] : 0 < 1-2*Seed.Coat.leak) hp).trans_le
        (h.local_step he ih)
    intro B hb
    by_cases he : S ⊆ B
    · rw [Subset.antisymm hb he]
    obtain ⟨e,he,hne⟩ := not_subset.mp he
    have hh := ih _ (erase_ssubset he)
    have hv : B ⊆ S.erase e := fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction,hb hy⟩
    refine (hh.2 B hv).trans ?_
    refine (mul_le_mul_of_nonneg_left (charged he) hh.1.le).trans ?_
    rw [← mul_assoc,mul_comm (total _ _)]
    exact mul_le_mul_of_nonneg_right (h.local_step he ih) (paid_pos _).le

theorem Gentle.positive (h : Gentle n f) : 0 < total f univ := (h.safe univ).1

end Angular
end Plaquette
