module

public import Plaquette.CanopySeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Assembling a single shift valid for the two copied fields. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] {r : T → T} {c : Bool → T → ℂ}
variable (a : Fin n) (b : Cycle d) (v : Part → ℝ) (f : Field Part n d)


theorem Twin.joined [DecidableEq T] (hc : Twin r c) :
    let m := fun s => total a b v c (side a b (copy a b f s) s)
    let h := ∑ j, Grove.atom (hit a j) (cross a b f c j)
    Grove.FitsAt (routed a b r) (value v f c) (m false + h) (m true - h) := by
  choose u hu hs ht using (fun i => (lap_copies a b (f i)).face)
  have hp := hc.matches a b v f
  dsimp only
  rw [place a b f hu]
  have he : total a b v c (side a b f false) =
      total a b v c (side a b (copy a b f false) false) + delta a b c u := by
    funext z
    rw [Pi.add_apply,total,total,delta,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [side,hs]
    simp only [side,copy,Pi.add_apply,Complex.ofReal_add]
    ring
  have hg : total a b v c (side a b f true) =
      total a b v c (side a b (copy a b f true) true) - delta a b c u := by
    funext z
    rw [Pi.sub_apply,total,total,delta,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [side,ht]
    simp only [side,copy,Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_add]
    ring
  rwa [← he,← hg]

end Canopy
end Crystal
end Plaquette
