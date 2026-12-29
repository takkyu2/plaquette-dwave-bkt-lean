module

public import Plaquette.SwellReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Elementary cancellation of the zero-winding reference, with explicit relative margins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

variable {D T Z F Q C B : ℝ}

theorem relative (ht : 0 ≤ t) (hT : 1 ≤ T) (hε : ε ≤ t/2) (hB : B ≤ t/2)
    (h : |D-T| ≤ ε*T+B) : |D-T| ≤ t*T := by
  linarith only [h,hB,mul_le_mul_of_nonneg_left hT ht,
    mul_le_mul_of_nonneg_right hε (zero_le_one.trans hT)]

theorem divide_response (hu : t ≤ 1/2) (hT : 1 ≤ T) (hv : 0 < V)
    (hd : |D-T| ≤ t*T) (hq : |Q-V*T| ≤ t*(V*T)) (he : F*D = Q) :
    |F-V| ≤ 4*t*V := by
  have hp := zero_lt_one.trans_le hT
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hp
  have hh : T ≤ 2*D := by linarith [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right hu hp.le]
  have hz : 0 < D := by linarith
  apply (mul_le_mul_iff_of_pos_right hz).mp
  rw [show |F-V| * D=|(F-V)*D| by rw [abs_mul,abs_of_pos hz],sub_mul,he,show Q - V*D = (Q-V*T) - V*(D-T) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos hv]
  linarith only [hq,mul_le_mul_of_nonneg_left hd hv.le,
    mul_le_mul_of_nonneg_left hh (mul_nonneg ht hv.le)]

theorem divide_pair (hT : 1 ≤ T) (ha : 0 < α) (hd : |D-T| ≤ 1/1000*T)
    (hl : 997/1000*T ≤ Z) (hu : Z ≤ 1005/1000*T)
    (hc : |C*D - α*Z| ≤ 101/1000*(α*Z) + α/1000) :
    89/100*α ≤ C ∧ C ≤ 111/100*α := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  have hh : 0 < D := by linarith
  constructor <;> apply (mul_le_mul_iff_of_pos_right hh).mp <;> linarith only [hc₁,hc₂,mul_le_mul_of_nonneg_left hd₁ ha.le,
    mul_le_mul_of_nonneg_left hd₂ ha.le,mul_le_mul_of_nonneg_left hT ha.le,
    mul_le_mul_of_nonneg_left hl ha.le,mul_le_mul_of_nonneg_left hu ha.le,ha]

end Horizon
end Plaquette
