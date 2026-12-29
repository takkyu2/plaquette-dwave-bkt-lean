module

public import Plaquette.DimerContact
public import Plaquette.DimerHarvest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Mass from a single spatial inequality for the actual four-label readings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


open Optic Crystal.Light
variable [NeZero n] [Nonempty κ] {m N : ℕ} {g δ β : ℝ} (F : A.net.Transfer)

theorem condense (hd : 10^24 ≤ d)
    (hκ : (Fintype.card κ:ℝ) ≤ Real.exp (14*Fintype.card (Index n d)))
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : floorTemp n d ≤ β*g^2)
    (s : Commute (F.total g) A.net.tally)
    (hm : Optic.Mesh m δ) (hr : Time.Band.Fits (β/Optic.unit m δ) N)
    (hir : ∀ f, 80*((N:ℝ)+1)*(Optic.unit m δ*A.rate g)*
      Time.formOf (full (A.readings (F.total g) β δ m (N+1))) (lap f) ≤
        (1.001/4) * (2*n*dir f f)) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (F.avg g β) x y := by
  refine A.ordered F hm.upos hd hκ hg ((relax_more hi).trans (by norm_num)) hb hc s hr
    (A.exposure_sym F g m δ) (A.read_form (F.total_sym g) β hm) hir
    (A.reading_error (F.total_sym g) hm hg hi ?_) (A.local_pair F hg.le ((relax_more hi).trans (by norm_num)) hm ?_)
  · simpa only [Nat.cast_add,Nat.cast_one] using hr.left
  · rw [← le_div_iff₀ hm.upos]
    exact le_trans (by norm_num) (clock_long hm hg hi hc)


end ArrayData

end Dimer
end Mol
end Plaquette
