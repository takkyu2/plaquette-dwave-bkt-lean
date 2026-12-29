module

public import Plaquette.PrismExact
public import Plaquette.PrismRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Apply the rational intervals to the exact Green form, uniformly over the fixed local parameter box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)

/-- Keep the finite coefficient comparisons independent of the matrix representation. -/
def trio (A : Bool → Bool → Bool → Bool → ℝ) : Fin 3 → ℝ :=
  ![A false false false false,A false true false true,A true false false true]

theorem trio_range {T : Fin 5 → Reading} (g : NearRead T) (r : Bool)
    (A : Bool → Bool → Bool → Bool → ℝ)
    (v : ∀ a f m n, 2*0.0232*|A a f m n - combine (fun i => table r a f m n (T i))| ≤
      table r a f a f (T 4) + table r m n m n (T 4)) (k : Fin 3) :
    |trio A k - centers r k| ≤ 0.76 := by
  have d := final_cap g r
  fin_cases k
  · exact envelope g r 0 (v false false false false) d.1 d.1
  · exact envelope g r 1 (v false true false true) d.2 d.2
  · exact envelope g r 2 (v true false false true) d.2 d.2

theorem trio_rates (A : Bool → Bool → Bool → Bool → Bool → ℝ)
    (h : ∀ r i, |trio (A r) i - centers r i| ≤ 0.76) :
    ∃ P : Couplings, (∀ r, P.Jw r = 2 * A r true false false true) ∧
      (∀ r, P.Zw r = 2 * (A r false true false true - A r false false false false)) :=
  enclose_rates (fun r => trio (A r)) h

def scans (i : Fin 5) : Reading := read x y (weight (clean_of u) i)
def threeValues (r : Bool) := trio (weave (clean_of u) x y r)

theorem price_table (r a f m n : Bool) :
    (clean_of u).price (emit x y r a f) (emit x y r m n) =
      fun i => table r a f m n (scans u i) := by
  funext i
  exact three u (FunctionOf.measure_of (clean_of u) i) r a f m n

theorem read_good (p : Region U d μ t α) : NearRead (scans u) :=
  fun i m e => enclosing p u m i e

variable (p : Region U d μ t α)
include p

theorem value_range (r : Bool) (k : Fin 3) :
    |threeValues u r k - centers r k| ≤ 0.76 := by
  have g := read_good u p
  apply trio_range g r (weave (clean_of u) x y r)
  intro a f m n
  have hv := (clean_of u).bracket (high u r a f) (high u r m n) (by norm_num)
  simp only [price_table u] at hv
  exact hv

theorem rate_bounds :
    ∃ P : Couplings, (∀ r, P.Jw r = planar (clean_of u) x y r) ∧
      (∀ r, P.Zw r = vertical (clean_of u) x y r) := by
  exact trio_rates (weave (clean_of u) x y) (value_range u p)

end Prism

end Seven
end Plaquette
