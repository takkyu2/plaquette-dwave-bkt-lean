module

public import Plaquette.FlintSpec
public import Plaquette.SquareProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! All nonzero links change the two-colouring and have one of two strictly positive strengths. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

abbrev Label (r m q : ℕ) := Inside r m q ⊕ Bool × Channel m q
abbrev Vertex (n r m : ℕ) := Site n × Orb r m

def edge (g : ℝ) (e : Site n × Label r m q) := endpoints (model r m q 2 0 g 1 0) n e
def tint (x : Vertex n r m) := Square.color x.2

theorem inner (x : Site n) (i : Inside r m q) :
    edge g (x,.inl i) = ((x,(inside 0 g 1 i).1),(x,(inside 0 g 1 i).2.1),(inside 0 g 1 i).2.2) :=
  rfl

theorem outer (x : Site n) (b : Bool) (e : Channel m q) :
    edge (r:=r) g (x,.inr (b,e)) =
      ((x,wallAlong r b,e.1,e.2.2.2),
        (x+step b,none,mate e.1 e.2.1 e.2.2.1,e.2.2.2),weak m g) := by
  rcases e with ⟨a,s,i,j⟩
  simp only [edge,endpoints,model,wire,one_mul]

theorem strength (hg : 0 < g) (hu : g ≤ 1/2) (m : ℕ) :
    0 < weak m g ∧ weak m g < 1 := by
  constructor
  · unfold weak; positivity
  have hs : Real.sqrt (1/((m:ℝ)+1)) ≤ 1 := by
    rw [Real.sqrt_le_iff,one_pow]
    exact ⟨zero_le_one,div_le_one_of_le₀ (by simp) (by positivity)⟩
  exact (mul_le_of_le_one_right hg.le hs).trans_lt (by linarith)

theorem colored (e : Site n × Label r m q) (h : (edge g e).2.2 ≠ 0) :
    tint (edge g e).1 ≠ tint (edge g e).2.1 ∧
    ((edge g e).2.2 = 1 ∨ (edge g e).2.2 = weak m g) := by
  rcases e with ⟨x,i|⟨b,e⟩⟩
  · refine ⟨inner_color g 1 i h,?_⟩
    rcases i with ⟨z,a,j|k⟩ | ⟨z,i,j,v⟩ | ⟨b,i,a,s,j,v⟩
    · exact Or.inl rfl
    · exact (h rfl).elim
    · exact Or.inr rfl
    exact Or.inr (one_mul _)
  exact ⟨wire_color (1*weak m g) (wallAlong r b) none e,Or.inr (by rw [outer])⟩

end Flint
end Plaquette
