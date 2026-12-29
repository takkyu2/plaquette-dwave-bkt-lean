module

public import Plaquette.GroveOverlap
public import Plaquette.GroveBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gaussian cost for arbitrary complex shifts through a split. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable {H : α → Sq τ} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J}


theorem Frame.across [Nonempty κ] [Nonempty τ] (hf : Frame H F a P D p)
    {K : Type} [Fintype K] [DecidableEq K] {l : List α}
    {j : K → I} {f : K → Bool → Signal C α} {d : ℝ}
    (hs : Signals l f d) (ha : ∀ i, Coupled a (f i) (D (j i)))
    {w : K → ℂ} {h u v : I → ℂ} (hw : ∑ i, atom (j i) (w i) = h)
    {z x y : J → ℂ} (hz : FitsAt p z (u+h) (v-h)) (hx : FitsAt p x u u)
    (hy : FitsAt p y v v) :
    ‖series H l F z‖^2 ≤ Real.exp (6 * ∑ i, ‖w i‖^2*d^2) *
      ‖series H l F x‖ * ‖series H l F y‖ :=
  le_of_tendsto_of_tendsto ((hf.overlap l hz).norm.pow 2)
    (((hf.overlap l hx).norm.const_mul _).mul (hf.overlap l hy).norm)
    ((eventually_gt_atTop (0:ℕ)).mono (fun _ hn => bound u v h hs ha w hw hn))

end Grove
end Surface
end Plaquette
