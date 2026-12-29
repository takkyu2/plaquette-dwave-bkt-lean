module

public import Plaquette.ToneUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Zero-mode subtraction and diagonal resistances on every finite torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


def green (x : Site n) := (∑ p, wave p x / lam p) / vol n

theorem green_mass (n : ℕ) : ∑ x : Site n, green x = 0 := by
  simp only [green,← Finset.sum_div]
  rw [sum_comm]
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun p _ => ?_))
  rw [← Finset.sum_div,wave_sum]
  split
  · subst p; rw [(lam_zero 0).mpr rfl,div_zero]
  rw [zero_div]

theorem lap_green (x : Site n) :
    (lap n *ᵥ green) x = (if x = 0 then 1 else 0) - 1/vol n := by
  have h (p : Site n) : (∑ y, lap n x y * (wave p y/lam p)) =
      wave p x - (if p = 0 then 1 else 0) := by
    simp only [← mul_div_assoc,← Finset.sum_div]
    change (lap n *ᵥ wave p) x / lam p = _
    rw [lap_wave]
    split
    · subst p; rw [(lam_zero 0).mpr rfl,div_zero,wave_zero,sub_self]
    next hp => rw [sub_zero,mul_div_cancel_left₀ _ (mt (lam_zero p).mp hp)]
  change ∑ y, lap n x y * green y = _
  have v (y : Site n) : lap n x y * green y = (∑ p, lap n x y * (wave p y/lam p))/vol n := by
    rw [green,← mul_div_assoc,Finset.mul_sum]
  simp only [v,← Finset.sum_div]
  rw [sum_comm]
  simp only [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [show (fun p => wave p x) = fun p => wave x p from funext fun p => wave_swap p x,
    wave_sum,sub_div]
  split <;> simp [div_self (vol_pos n).ne']

theorem green_eq (x : Site n) : green x = pole 0 x :=
  congrFun (unique_pole 0 (green_mass n) lap_green) x

def diag (n k : ℕ) := resistance ((k:Coord n),(k:Coord n)) 0
def term (k : ℕ) (r p : Coord n) := (1-C (r*(k:Coord n)))/(2-C p-C (r-p))

theorem diag_eq (n k : ℕ) :
    diag n k = (∑ r : Coord n, ∑ p, term k r p)/vol n := by
  rw [diag,resistance_eq,sub_zero,← green_eq,← green_eq,green,green,← sub_div,
    ← Finset.sum_sub_distrib,← mul_div_assoc,Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type,sum_comm (f:=fun r p : Coord n => term k r p)]
  refine sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft p) (fun r => term k r p)]
  refine sum_congr rfl fun q _ => ?_
  simp only [wave,phase,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,C_zero,lam,
    Equiv.coe_addLeft,term,add_sub_cancel_left,add_mul]
  rw [← sub_div,div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Diagonal
end Height
end Plaquette
