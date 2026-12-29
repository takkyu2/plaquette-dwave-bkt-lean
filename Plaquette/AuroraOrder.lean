module

public import Plaquette.DimerOrder
public import Plaquette.AuroraCondense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A zero-mode lower bound down to the dimension-dependent low-temperature thresholds. -/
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


namespace Solid
variable (S : Solid n)


open Crystal.Light Optic
variable {g β : ℝ}

theorem warm_east (hd : 0 < d) (he : Even d) (hl : 10^24 ≤ d)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : Aurora.start n d ≤ β*g^2) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y,
      (S.data hd).bare ((S.transfer hd).avg g β) x y := by
  let _ : NeZero n := ⟨by have hn := S.lower; omega⟩
  obtain ⟨m,δ,hm⟩ := choose_mesh
  obtain ⟨N,hr⟩ := Sheet.fits_exists (ArrayData.warm_clock hm hg hi hc)
  have ht : 80*((N+1:ℕ):ℝ) ≤ β/Optic.unit m δ := by
    simpa only [Nat.cast_add,Nat.cast_one] using hr.left
  refine (S.data hd).warm_order (S.transfer hd) hl (dimension n d) hg hi hb hc
    (S.conserved hd g) hm hr (fun f => ?_)
  simpa only [Nat.cast_add,Nat.cast_one,Fold.Q] using
    Fold.spatial_rate S hd he hg hm ht (Nat.succ_pos N) f


end Solid

end Dimer
end Mol
end Plaquette
