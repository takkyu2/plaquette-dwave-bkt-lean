module

public import Plaquette.FlintBead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! One nonzero channel per segment suffices to connect each subdivided line. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

variable {s : Vertex n r m → Prop} {x : Site n} {z : Bead r}

def strand (m : ℕ) (hq : 0 < q) : Channel m q := ((false,0),true,⟨0,hq⟩,0)

theorem Flat.line (h : Flat q g s) (hg : 0 < g) (hq : 0 < q) (x : Site n) (a : Bool)
    (i : Fin (r+1)) : s (center x (nodeAlong a i)) ↔ s (center x none) := by
  refine Fin.induction ?_ (fun j ih => ?_) i
  · simp [nodeAlong]
  have he := h (x,.inl (.inr (.inr (a,j,strand m hq))))
    (show 1*weak m g ≠ 0 by unfold weak;positivity)
  have hi := h.bead hg x (nodeAlong a j.succ)
    (mate (false,0) true (⟨0,hq⟩:Fin q)) 0
  exact hi.symm.trans (he.symm.trans ih)

theorem Flat.step (h : Flat q g s) (hg : 0 < g) (hq : 0 < q) (x : Site n) (a : Bool) :
    s (center (x+Plaquette.step a) none) ↔ s (center x none) := by
  have he := h (x,.inr (a,strand m hq)) (show 1*weak m g ≠ 0 by unfold weak;positivity)
  have hi := h.bead hg (x+Plaquette.step a) none
    (mate (false,0) true (⟨0,hq⟩:Fin q)) 0
  exact hi.symm.trans (he.symm.trans (h.line hg hq x a (Fin.last r)))

end Flint
end Plaquette
