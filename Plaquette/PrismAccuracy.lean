module

public import Plaquette.PrismErrors
public import Plaquette.PrismMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform additive accuracy for all measured matrix elements. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

theorem dot_error {v x w y : Vec} {a b c d : ℝ} (h : Size (v-x) a) (k : Size (w-y) b)
    (hx : Size x c) (hy : Size y d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : a*(b+d)+c*b ≤ 0.004) : |v ⬝ᵥ w / 2 - x ⬝ᵥ y / 2| ≤ 1/500 := by
  have z : Size w (b+d) := by simpa only [sub_add_cancel] using k.add hy hb hd
  have m := h.abs z ha (add_nonneg hb hd)
  have n := hx.abs k hc hb
  rw [sub_dotProduct] at m
  rw [dotProduct_sub] at n
  exact abs_le.mpr (by constructor <;> linarith only
    [hr,(abs_le.mp m).1,(abs_le.mp m).2,(abs_le.mp n).1,(abs_le.mp n).2])

variable {K : Op Orb}
def leftMap (p : Clean K) (i : Fin 5) : Op Orb :=
  if i = 0 then 1 else if i = 1 ∨ i = 2 then p.TA else p.both

def rightMap (p : Clean K) (i : Fin 5) : Op Orb :=
  if i = 4 then p.both else if i = 0 ∨ i = 1 then p.RA else p.RB * p.TA

def weight (p : Clean K) (i : Fin 5) : Op Orb := (leftMap p i)ᵀ * rightMap p i

def measure (p : Clean K) (x y : Vec) (m l : Mark) (i : Fin 5) :=
  (ket x y m ⬝ᵥ (weight p i *ᵥ ket x y l))/2

variable {U d μ t α E : ℝ} {x y : Vec} (p : Region U d μ t α)
    (u : Verified (h U d μ t α) x y E) (m : Mark)

include p

theorem accuracy (l : Mark) (i : Fin 5) :
    |observation Data.pair m l i - measure (clean_of u) x y m l i| ≤ 0.002 := by
  have k := ket_size u m
  have j := ket_size u l
  let q := clean_of u
  rw [measure,weight,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  fin_cases i
  · norm_num [observation,LHS,RHS,leftMap,rightMap,one_mulVec,
      ← mulVec_mulVec]
    exact dot_error (column_close u m) (near_A p u l)
      k (q.first_size j)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [observation,LHS,RHS,leftMap,rightMap,one_mulVec,
      ← mulVec_mulVec]
    exact dot_error (rem_A p u m) (near_A p u l)
      (q.first_rem k) (q.first_size j)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [observation,LHS,RHS,leftMap,rightMap,one_mulVec,
      ← mulVec_mulVec]
    exact dot_error (rem_A p u m) (near_B p u l)
      (q.first_rem k) (q.second_size j)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [observation,LHS,RHS,leftMap,rightMap,one_mulVec,
      ← mulVec_mulVec]
    exact dot_error (rem_B p u m) (near_B p u l)
      (q.second_rem k) (q.second_size j)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [observation,LHS,RHS,leftMap,rightMap,one_mulVec,
      ← mulVec_mulVec]
    exact dot_error (rem_B p u m) (rem_B p u l)
      (q.second_rem k) (q.second_rem j)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Prism

end Seven
end Plaquette
