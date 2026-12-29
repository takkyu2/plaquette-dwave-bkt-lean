module

public import Plaquette.PrismRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Explicit bounds on the residual Gram diagonal and on the error in the four retained terms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def priceCenter (r : Bool) (k : Fin 3) :=
  combine (fun i => row r k (centerAt i))

def centers (r : Bool) : Fin 3 → ℝ :=
  if r then ![1.559,43.520,34.957] else ![0.815,38.781,33.151]

set_option maxHeartbeats 800000 in
theorem center_comparison (r : Bool) (k : Fin 3) :
    |priceCenter r k - centers r k| ≤ 0.0005 := by
  cases r <;> fin_cases k <;>
    norm_num [priceCenter,centers,combine,row,aligned,opposed,tunnel,centerAt,approx]

theorem prod_cap {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : x*y ≤ a*b :=
  (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

variable {T : Fin 5 → Reading} (g : NearRead T)
include g

theorem price_error (r : Bool) (k : Fin 3) :
    |combine (fun i => row r k (T i)) - centers r k| ≤ 0.057 := by
  have q (i : Fin 5) (e : i ≠ 4) := abs_le.mp (row_err g i e r k)
  obtain ⟨a,b⟩ := q 0 (by decide)
  obtain ⟨c,d⟩ := q 1 (by decide)
  obtain ⟨e,f⟩ := q 2 (by decide)
  obtain ⟨j,h⟩ := q 3 (by decide)
  obtain ⟨m,n⟩ := abs_le.mp (center_comparison r k)
  simp only [combine,priceCenter] at m n ⊢
  norm_num [radiusAt,ceilingAt] at a b c d e f j h
  exact abs_le.mpr (by constructor <;> linarith only [a,b,c,d,e,f,j,h,m,n])

theorem final_cap (r : Bool) :
    aligned r (T 4) ≤ 0.0162 ∧ opposed r (T 4) ≤ 0.0162 := by
  have a : |T 4 (false,0)| ≤ 0.0845 := by
    have q := nearby (g 4 (false,0) (by decide))
    norm_num [centerAt,approx] at q ⊢;exact q
  have b : |T 4 (true,0)| ≤ 0.0095 := by
    have q := nearby (g 4 (true,0) (by decide))
    norm_num [centerAt,approx] at q ⊢;exact q
  have c : |T 4 (false,1)| ≤ 0.0085 := by
    have q := nearby (g 4 (false,1) (by decide))
    norm_num [centerAt,approx] at q ⊢;exact q
  have d : |T 4 (true,1)| ≤ 0.0265 := by
    have q := nearby (g 4 (true,1) (by decide))
    norm_num [centerAt,approx] at q ⊢;exact q
  cases r <;> simp [aligned,opposed,sq]
  · constructor <;> linarith only [prod_cap a c,prod_cap b d,prod_cap a b,prod_cap c d]
  · constructor <;> linarith only [prod_cap a d,prod_cap b c,prod_cap a a,prod_cap b b,
      prod_cap c c,prod_cap d d]

theorem envelope {X a b : ℝ} (r : Bool) (k : Fin 3)
    (h : 2*0.0232*|X-combine (fun i => row r k (T i))| ≤ a+b)
    (p : a ≤ 0.0162) (q : b ≤ 0.0162) :
    |X-centers r k| ≤ 0.76 := by
  obtain ⟨v,w⟩ := abs_le.mp (price_error g r k)
  have j : |X-combine (fun i => row r k (T i))| ≤ 0.7 := by linarith only [h,p,q]
  exact abs_le.mpr (by constructor <;> linarith only [v,w,(abs_le.mp j).1,(abs_le.mp j).2])

end Prism

end Seven
end Plaquette
