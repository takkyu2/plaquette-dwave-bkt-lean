module

public import Plaquette.TideExtension
public import Mathlib.Analysis.Calculus.MeanValue
public import Plaquette.HedgeDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Complex source polynomials agree when all single-pair variations agree. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

open Hedge
open Crystal.Canopy (data)

theorem path {M : Hedge.Book I} {v w : I → ℂ}
    (h : Hedge.act w M = Hedge.act v M) :
    poly M v = poly M w := by
  have he (z : ℂ) : HasDerivAt (fun x : ℂ => poly M (v+x • (w-v))) 0 z := by
    have hb := poly_diff M v (w-v) z
    rw [map_sub,LinearMap.sub_apply,h,sub_self,show ∀ u, poly (0 : Hedge.Book I) u = 0 from
      fun u => by simp [poly]] at hb
    exact hb
  have hf := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt)
    (fun x => (he x).deriv) (0:ℂ) 1
  simpa using hf

variable [Nonempty κ]

theorem same_series (H : α → Sq κ) (l : List α) (F : I → Duo κ α) (v w : I → ℂ)
    (h : ∀ y, Test y → integralPair F v y = integralPair F w y) :
    Grove.series H l F v = Grove.series H l F w := by
  change poly (data H l F) (-v) = poly (data H l F) (-w)
  apply path
  rw [map_neg,map_neg,LinearMap.neg_apply,LinearMap.neg_apply]
  congr 1
  funext s
  rw [evaluate,evaluate,h _ (varying H l _)]

end Tide
end Surface
end Plaquette
