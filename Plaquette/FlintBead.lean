module

public import Plaquette.FlintColor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Internal connectivity first along a square, then between the two groups of copies. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

def Flat (q : ℕ) (g : ℝ) (s : Vertex n r m → Prop) :=
  ∀ e : Site n × Label r m q, (edge g e).2.2 ≠ 0 → (s (edge g e).1 ↔ s (edge g e).2.1)

variable {s : Vertex n r m → Prop} {x : Site n} {z : Bead r}

def center (x : Site n) (z : Bead r) : Vertex n r m := (x,z,(false,0),0)

theorem Flat.face (h : Flat q g s) (x : Site n) (z : Bead r) (a : Copy m) (j : Fin 4) :
    s (x,z,a,j) ↔ s (x,z,a,0) := by
  have hi (i : Fin 4) : s (x,z,a,i) ↔ s (x,z,a,i+1) :=
    h (x,.inl (.inl (z,a,.inl i))) one_ne_zero
  fin_cases j
  · exact Iff.rfl
  · exact (hi 0).symm
  · exact ((hi 0).trans (hi 1)).symm
  exact hi 3

theorem Flat.bead (h : Flat q g s) (hg : 0 < g) (x : Site n) (z : Bead r)
    (a : Copy m) (j : Fin 4) : s (x,z,a,j) ↔ s (center x z) := by
  have hi (i k : ZMod (m+1)) : s (x,z,(false,i),0) ↔ s (x,z,(true,k),0) :=
    h (x,.inl (.inr (.inl (z,i,k,0)))) (show weak m g ≠ 0 by unfold weak;positivity)
  refine (h.face x z a j).trans ?_
  rcases a with ⟨b,a⟩
  cases b
  · exact (hi a 0).trans (hi 0 0).symm
  exact (hi 0 a).symm

end Flint
end Plaquette
