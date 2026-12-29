module

public import Plaquette.LaceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Total variation control with all signs retained and both axes at the same width. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

open Horizon
variable {n : ℕ} {f : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}


variable {p M α : ℝ}
theorem divide_signed {T D A B : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hT : 1 ≤ T) (hB : |B| ≤ 1) (hd : |D-T| ≤ t*T) (ha : |A*D-B*T| ≤ t*T) :
    |A-B| ≤ 4*t := by
  have hh : T ≤ 2*D := by linarith [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right hu (zero_le_one.trans hT)]
  have hz : 0 < D := by linarith
  apply (mul_le_mul_iff_of_pos_right hz).mp
  rw [← abs_of_pos hz,← abs_mul,abs_of_pos hz,show (A-B)*D = (A*D-B*T)-B*(D-T) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith only [ha,hd,mul_le_of_le_one_left (abs_nonneg (D-T)) hB,
    mul_le_mul_of_nonneg_left hh ht]

theorem test_bound (h : Ready p M α ε t n) (ht : 0 < t) (hu : t ≤ 1/2)
    (hK : 1344000 ≤ K) (hc : Close p M 1 (5*ε) K (0:Site n) 0 (closedRatio G k β n))
    (hk : valid (Mode n P) k) : Controls G k β n K (4*t) := by
  intro f hf
  have hp : 0 < K := by linarith
  have h₁ := relative ht.le (theta_sq hK) h.free h.count (hc.plain hp (closed_sum G k β hk))
  apply divide_signed ht.le hu (theta_sq hK) (hf.bdd hp) h₁
  rw [← mul_div_assoc,mul_one]
  have he : deviation (5*ε) (leak p n) * theta K ^ 2 + Horizon.total p M 1 n ≤ t*theta K^2 := by
    linarith only [h.count,mul_le_mul_of_nonneg_right h.free (sq_nonneg (theta K)),
      mul_le_mul_of_nonneg_left (theta_sq hK) ht.le]
  apply le_trans _ he
  have hs := (profile_sum hp (0:Site n) 0).hasSum
  rw [← mass,mass_self hp] at hs
  refine integrate ?_ ((hf.read (G:=G) hk β).sub (hf.target hp (0:Site n)))
    ((hs.mul_left _).add (toll_sum _ _ _).hasSum)
  intro w
  have hh := hc w
  rw [gain_self,one_mul,one_mul,one_mul] at hh
  rw [← mul_sub]
  exact (hf.mul _ _).trans hh

end SpinWave
end Plaquette
