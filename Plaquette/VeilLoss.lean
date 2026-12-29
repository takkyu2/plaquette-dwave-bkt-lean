module

public import Plaquette.VeilMob
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Any moment bound for simultaneous odd edges gives a norm bound on the signed sum that has a large component. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

variable {F : Part n → ℂ} {c : Current n → ℂ}

theorem Spectrum.loss (h : Spectrum F c) (hp : 0 ≤ p)
    (hh : ∀ A, ‖mob F A‖ ≤ 2 * (cap/4)^A.card * p) :
    ‖∑' j, (cleared c j - c j)‖ ≤ Veil.loss n * (2*p) := by
  have ht := cap_pos
  rw [h.miss.tsum_eq]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (lose n) (by positivity : 0 ≤ 2*p)))
  rw [sum_mul]
  refine sum_le_sum fun A _ => ?_
  rw [weight,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [force,norm_div,norm_pow,norm_neg,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  refine (hh A).trans ?_
  calc
    _ ≤ 2 * cap ^ A.card * p := by gcongr;linarith
    _ = cap ^ A.card * (2*p) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by positivity)

end Veil
end Plaquette
