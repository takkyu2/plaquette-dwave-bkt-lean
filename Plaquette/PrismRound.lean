module

public import Plaquette.PrismScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Error propagation for the three bilinear forms. The channel radii enter before rounding the final couplings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def centerAt (i : Fin 5) (m : Mark) := approx m.1 m.2 i
def ceilingAt : Fin 5 → ℝ := ![20.1,1.16,0.24,0.109,0.082]
def radiusAt (i : Fin 5) := 0.0025 * (2 * ceilingAt i + 0.0025)
def NearRead (T : Fin 5 → Reading) : Prop :=
  ∀ (i : Fin 5) (m : Mark), m.2 ≠ 2 ∨ i ≠ 4 → |T i m - centerAt i m| ≤ 0.0025

theorem center_le (i : Fin 5) (m : Mark) : |centerAt i m| ≤ ceilingAt i := by
  obtain ⟨j,k⟩ := m
  cases j <;> fin_cases k <;> fin_cases i <;> norm_num [centerAt,approx,ceilingAt]

theorem nearby {x p : ℝ} (e : |x-p| ≤ 0.0025) : |x| ≤ |p| + 0.0025 := by
  have q := abs_add_le (x-p) p
  rw [sub_add_cancel] at q
  exact q.trans (by linarith)

variable {T : Fin 5 → Reading} (g : NearRead T)
include g

theorem pair_le (i : Fin 5) (d : i ≠ 4) (m n : Mark) :
    |T i m * T i n - centerAt i m * centerAt i n| ≤ radiusAt i := by
  have a := g i m (.inr d)
  have b := g i n (.inr d)
  have j : |T i n| ≤ ceilingAt i + 0.0025 :=
    (nearby b).trans (add_le_add_left (center_le i n) _)
  have q := mul_le_mul a j (abs_nonneg _) (by norm_num)
  have w := mul_le_mul (center_le i m) b (abs_nonneg _)
    ((abs_nonneg _).trans (center_le i m))
  rw [show T i m * T i n - centerAt i m * centerAt i n =
    (T i m - centerAt i m) * T i n + centerAt i m * (T i n - centerAt i n) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,radiusAt]
  linarith only [q,w]

omit g in
theorem twice {x y a b s : ℝ} (p : |x-a| ≤ s) (q : |y-b| ≤ s) :
    |4*(x+y)-4*(a+b)| ≤ 8*s := by
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,
    (abs_le.mp q).1,(abs_le.mp q).2])

omit g in
theorem times_four {x y z w a b c d s : ℝ} (p : |x*x-a*a| ≤ s) (q : |y*y-b*b| ≤ s)
    (u : |z*z-c*c| ≤ s) (v : |w*w-d*d| ≤ s) :
    |2*(x^2+y^2+z^2+w^2)-2*(a^2+b^2+c^2+d^2)| ≤ 8*s := by
  simp only [abs_le,sq] at *
  rcases p with ⟨p1,p2⟩; rcases q with ⟨q1,q2⟩
  rcases u with ⟨u1,u2⟩; rcases v with ⟨v1,v2⟩
  constructor <;> linarith only [p1,p2,q1,q2,u1,u2,v1,v2]

def row (r : Bool) (k : Fin 3) (D : Reading) :=
  if k = 0 then aligned r D else if k = 1 then opposed r D else tunnel r D

theorem row_err (i : Fin 5) (d : i ≠ 4) (r : Bool) (k : Fin 3) :
    |row r k (T i) - row r k (centerAt i)| ≤ 8 * radiusAt i := by
  have e := pair_le g i d
  fin_cases k
  · cases r <;> exact twice (e _ _) (e _ _)
  · cases r
    · exact twice (e _ _) (e _ _)
    · exact times_four (e _ _) (e _ _) (e _ _) (e _ _)
  · cases r
    · change |4 * (_ * _) - 4 * (_ * _)| ≤ _
      rw [← mul_sub,abs_mul]
      have q := e (false,2) (true,2)
      norm_num
      linarith only [q,abs_nonneg (T i (false,2) * T i (true,2) -
        centerAt i (false,2) * centerAt i (true,2))]
    · have a := e (false,2) (false,2)
      have b := e (true,2) (true,2)
      change |2 * (_^2 + _^2) - 2 * (_^2 + _^2)| ≤ _
      simp only [sq]
      exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,
        (abs_le.mp b).1,(abs_le.mp b).2,abs_nonneg (T i (true,2)*T i (true,2) -
          centerAt i (true,2)*centerAt i (true,2))])

end Prism

end Seven
end Plaquette
