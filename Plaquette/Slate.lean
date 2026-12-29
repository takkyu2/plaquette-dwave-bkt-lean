module

public import Plaquette.ToneAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The additive constant in the diagonal lattice potential. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


open Diagonal

def adjusted (k : ℕ) := series k - log (1+(k:ℝ))

theorem rises : Monotone adjusted := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := log_le_sub_one_of_pos (show 0 < (1+((k:ℝ)+1))/(1+(k:ℝ)) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have hs : (1+((k:ℝ)+1))/(1+(k:ℝ))-1 ≤ odd k := by
    unfold odd
    field_simp
    linarith
  unfold adjusted series
  rw [sum_range_succ,Nat.cast_succ]
  linarith only [hs,h]

theorem adjusted_le (k : ℕ) : adjusted k ≤ 3 := by
  unfold adjusted
  linarith only [series_high k,show 0 ≤ 3/(1+(k:ℝ)) by positivity]

def shift := ⨆ k, adjusted k

theorem shifted (k : ℕ) : adjusted k ≤ shift :=
  le_ciSup (f:=adjusted) (show BddAbove (Set.range adjusted) from
    ⟨3,by rintro _ ⟨j,rfl⟩; exact adjusted_le j⟩) k

theorem falls : Antitone (fun k : ℕ => adjusted k + 3/(1+(k:ℝ))) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold adjusted series
  rw [sum_range_succ,Nat.cast_succ]
  linarith only [odd_high k]

theorem shift_le (k : ℕ) : shift ≤ adjusted k + 3/(1+(k:ℝ)) := by
  refine ciSup_le fun j => ?_
  rcases le_total j k with h|h
  · exact (rises h).trans (le_add_of_nonneg_right (by positivity))
  exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 3/(1+(j:ℝ)))).trans (falls h)

theorem log_series {k : ℕ} (hk : 0 < k) :
    |series k - log k - shift| ≤ 4/(k:ℝ) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h := log_le_sub_one_of_pos (show 0 < (1+(k:ℝ))/k by positivity)
  rw [log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at h
  have hu := log_le_log hp (show (k:ℝ) ≤ 1+k by linarith)
  have hl : 3/(1+(k:ℝ)) ≤ 3/k := div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
  have ha := shift_le k
  have hb := shifted k
  unfold adjusted at ha hb
  rw [abs_le]
  simp only [div_eq_mul_inv] at h ha hl ⊢
  constructor <;> linarith [inv_pos.mpr hp]

end Slate
end Height
end Plaquette
