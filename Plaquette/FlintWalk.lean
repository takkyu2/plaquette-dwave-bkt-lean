module

public import Plaquette.FlintChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Pass from the two unit translations to the entire graph of physical sites. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Flint
open Square Result Filter Topology
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {g U : ℝ}

variable {s : Vertex n r m → Prop} {x : Site n} {z : Bead r}

theorem Flat.iterate (h : Flat q g s) (hg : 0 < g) (hq : 0 < q)
    (x : Site n) (a : Bool) (k : ℕ) :
    s (center (x+k • Plaquette.step a) none) ↔ s (center x none) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,← add_assoc]
    exact (h.step hg hq _ _).trans ih

theorem Flat.torus (h : Flat q g s) (hg : 0 < g) (hq : 0 < q)
    (u : Vertex n r m) : s u ↔ s (center 0 none) := by
  rcases u with ⟨x,z,a,i⟩
  refine (h.bead hg x z a i).trans ?_
  have hh : s (center x z) ↔ s (center x none) := by
    rcases z with _|⟨b,j⟩
    · exact Iff.rfl
    simpa [nodeAlong] using h.line hg hq x b j.succ
  refine hh.trans ?_
  have he : (0:Site n) + x.1.val • Plaquette.step false + x.2.val • Plaquette.step true = x := by
    ext <;> simp [Plaquette.step,nsmul_eq_mul]
  have hx := h.iterate hg hq ((0:Site n)+x.1.val • Plaquette.step false) true x.2.val
  rw [he] at hx
  exact hx.trans (h.iterate hg hq 0 false x.1.val)

def linked (q : ℕ) (g : ℝ) (u v : Vertex n r m) :=
  ∃ e : Site n × Label r m q, (edge g e).2.2 ≠ 0 ∧
    ((edge g e).1 = u ∧ (edge g e).2.1 = v ∨ (edge g e).1 = v ∧ (edge g e).2.1 = u)

theorem connected (hg : 0 < g) (hq : 0 < q) (u v : Vertex n r m) :
    Relation.ReflTransGen (linked q g) u v := by
  have h : Flat q g (Relation.ReflTransGen (linked q g) u) := by
    intro e he
    exact ⟨fun f => f.tail ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩,
      fun f => f.tail ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩⟩
  exact (h.torus hg hq v).mpr ((h.torus hg hq u).mp .refl)

end Flint
end Plaquette
