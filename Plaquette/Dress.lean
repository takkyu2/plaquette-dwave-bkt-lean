module

public import Plaquette.Shed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A normalized local factor on the union of active and excluded supports. Constants shared by several terms are counted once. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommRing R] [Algebra ℂ R]
    {f : Finset α → R} {u : α → R} {w : α → ℂ}


def dressed (G : Contact α) (D : Finset α) (w : α → ℂ) (f : Finset α → R) :=
  fuse (fun A B => piece G w (fringe G D A) B • f A)

theorem dressed_total (hn : gas G w D ≠ 0) (f : Finset α → R) :
    gas G w D • total (dressed G D w f) D =
      ∑ A ∈ D.powerset, gas G w (exterior G D A) • f A := by
  rw [total,dressed,fuse_total,Finset.smul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_smul,piece_total,quotGas,smul_smul,mul_div_cancel₀ _ hn,exterior_eq]

theorem fringe_split (hx : Apart G A B) (U : Finset α) (hb : V ⊆ B) (w : α → ℂ) (D : Finset α) :
    piece G w (fringe G D (U∪V)) A = piece G w (fringe G D U) A := by
  refine piece_congr (fun y hy => ?_) G w
  rw [mem_fringe,mem_fringe]
  exact and_congr_right fun _ =>
    ⟨fun ⟨x,hx',he⟩ => ⟨x,(mem_union.mp hx').resolve_right
      (fun h => hx.symm _ (hb h) _ hy he),he⟩,fun ⟨x,hx,he⟩ => ⟨x,mem_union_left _ hx,he⟩⟩

theorem Factor.dressed (h : Factor G D f) (w : α → ℂ) :
    Factor G D (Polymer.dressed G D w f) := by
  refine ⟨by simp [Polymer.dressed,h.unit],fun A ha B hb he => ?_⟩
  refine fuse_split he.disjoint _ (fun X hx Y hy U hu V hv => ?_)
  have hp := he.sub hu hv
  rw [hp.piece,fringe_split (he.sub hu (Subset.refl _)) X hy]
  rw [union_comm X Y,fringe_split (he.symm.sub hv (Subset.refl _)) Y hx,
    h.split _ (hy.trans hb) _ (hx.trans ha) (he.symm.sub hy hx),mul_comm (f Y)]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

end Polymer
end Plaquette
