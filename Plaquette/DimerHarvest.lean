module

public import Plaquette.DimerBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A finite-volume ordering criterion for the two-molecule unit cell. -/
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


open Crystal.Light

variable (F : A.net.Transfer) {g β τ : ℝ} {N : ℕ} [NeZero n] [Nonempty κ]
  (ht : 0 < τ) (hd : 10^24 ≤ d)
  (hκ : (Fintype.card κ:ℝ) ≤ Real.exp (14*Fintype.card (Index n d)))
  (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β) (hc : floorTemp n d ≤ β*g^2)
  (s : Commute (F.total g) A.net.tally) (hr : Time.Band.Fits (β/τ) N)
include ht hd hκ hg hi hb hc s hr

theorem ordered {B : Grid n d → Sq κ} {R : Readings n d (N+1)}
    (hs : ∀ x, (B x)ᵀ = B x)
    (hm : ∀ u v, u ≠ v → ∀ w : Grid n d → ℝ,
      Time.pair (τ • F.total g) (β/τ) (Surface.lag u v) (Time.mix w B) (Time.mix w B) =
        Time.formOf (R u v) w)
    (hir : ∀ f, 80*((N:ℝ)+1)*(τ*A.rate g)*Time.formOf (full R) (lap f) ≤
        (1.001/4) * (2*n*dir f f))
    (he : ∀ u x y, 80*(τ*A.rate g)*|R u u x y| ≤ 0.000001)
    (hq : ∀ x y, |A.bare (F.avg g β) x y -
      joint (τ • F.total g) (β/τ) 4176 B (A.adjust g) x y| ≤ 0.00001) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (F.avg g β) x y := by
  refine Light.extract A.lower A.upper hd ((F.total_sym g).smul τ)
    (mul_pos ht (A.rate_pos hg)) (A.adjust_sym g) hs hr (A.duration ht hc hr) hm hir
    he (fun x => ?_) hq (A.balance_window F ht hd hκ hg hi hb hc s)
  rw [equal,A.rescale F g β ht]
  exact A.adjust_diag F hg.le hi β x

end ArrayData

end Dimer
end Mol
end Plaquette
