module

public import Plaquette.CoatTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The inverse has even, real coefficients, so each physical symmetry gives an exact reindexing at both cutoffs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

def FixedBy (F : Errors n) (p : Picture n) :=
  ∀ A ∈ pieces n, ∀ b, On A b → F (carry p A) (rotate p b) = F A b

def Symm (F : Errors n) :=
  (∀ o, FixedBy F (frameOnly (Coarse.relocate o))) ∧
    FixedBy F (frameOnly (exchange n)) ∧ FixedBy F (frameOnly (reverseX n)) ∧
    FixedBy F (reverseAll n)

theorem change_tiles (p : Picture n) (N M : ℕ) :
    (change p).finsetCongr (tiles n N M) = tiles n N M := by
  ext r
  obtain ⟨r,rfl⟩ := (change p).surjective r
  rw [pass_mem,mem_tiles,mem_tiles]
  change _ ↔ carry p r.1 ∈ pieces n ∧ rotate p r.2.1 ∈ box (carry p r.1) N ∧
    rotate p r.2.2 ∈ box (carry p r.1) M
  rw [carry_box,carry_box,carry_pieces]

theorem change_shell (p : Picture n) (r : Tile n) :
    shell (change p r) = p.label (shell r) := carry_region p r.1

theorem FixedBy.action (h : FixedBy F π₀) (N M i : ℕ) (a : ℝ) :
    (kit n N M).Action (store F (inverse a i)) π₀ := by
  refine ⟨change π₀,change_tiles π₀ _ _,?_,change_shell π₀,?_,?_⟩
  · intro r r'
    simp only [kit,graph,change_shell]
    exact π₀.band_preserve _ _ _
  · intro r hr
    obtain ⟨h₁,h₂,_⟩ := mem_tiles.mp hr
    change F (carry π₀ r.1) (rotate π₀ r.2.1) *
      ∏ e ∈ carry π₀ r.1, inverse a i (rotate π₀ r.2.2 e) = _
    rw [h _ h₁ _ (mem_box.mp h₂).1,carry,pass_prod,store]
    refine congrArg (_*·) (prod_congr rfl fun e _ => ?_)
    have hv : Theta.Small (Theta.breadth i) (inverse a i) := Theta.inverse_small ..
    cases he : direction π₀ e.2 <;> simp [rotate_at,he,Coarse.signed,hv.reflect]
  intro r _
  change realJ (rotate π₀ r.2.1 + rotate π₀ r.2.2) = _
  rw [← rotate_add,rotate_real];rfl

theorem Symm.acts (h : Symm F) (N M i : ℕ) (a : ℝ) :
    (kit n N M).Ensemble (store F (inverse a i)) :=
  ⟨fun o => (h.1 o).action _ _ _ _,h.2.1.action _ _ _ _,h.2.2.1.action _ _ _ _,
    h.2.2.2.action _ _ _ _⟩

end Coat

end Seed
end Plaquette
