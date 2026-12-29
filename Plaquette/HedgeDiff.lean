module

public import Plaquette.HedgeIndex
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All directional derivatives are insertions without repeated paired labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Hedge
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]


open Grove

omit [Fintype I] in
theorem mono_diff (v w : I → ℂ) (s : Fock I) (z : ℂ) :
    HasDerivAt (fun y : ℂ => mon (v+y • w) s)
      (∑ i ∈ s, mon (v+z • w) (s.erase i) * w i) z := by
  have hh (i : I) (_ : i ∈ s) : HasDerivAt (fun y => v i + y * w i) (w i) z := by
    simpa only [one_mul] using (((hasDerivAt_id' z).mul_const (w i)).const_add (v i))
  exact HasDerivAt.fun_finsetProd hh

theorem poly_diff (M : Book I) (v w : I → ℂ) (z : ℂ) :
    HasDerivAt (fun y : ℂ => poly M (v + y • w)) (poly (act w M) (v + z • w)) z := by
  have he := HasDerivAt.sum (u := univ)
    (fun s _ => (mono_diff v w s z).mul_const (M s))
  simp only [reindex] at he
  have hx : (∑ s : Fock I, fun y : ℂ => mon (v+y • w) s * M s) =
      fun y : ℂ => poly M (v+y • w) := by funext y; simp [poly,Finset.sum_apply]
  rwa [hx] at he

end Hedge
end Surface
end Plaquette
