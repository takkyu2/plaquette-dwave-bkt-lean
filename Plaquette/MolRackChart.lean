module

public import Plaquette.MolRackDegree
public import Plaquette.MolRackSimple
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The interpolation satisfies every hypothesis of the finite electron thermal estimate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable (G : RouteMap V E) (S : Shifts J O)

variable [Fintype O]
def target (J O : Type) [Fintype J] [Fintype O] := Region.Control.price (load J O) flat
def radius (J O : Type) [Fintype J] [Fintype O] (R : ℝ) :=
  Region.cap (load J O) (Line.allowance J (highRate R) flat)

theorem target_pos (J O : Type) [Fintype J] [Fintype O] : 0 < target J O := by
  have := flat_pos
  unfold target Region.Control.price
  positivity

theorem radius_pos (J O : Type) [Fintype J] [Fintype O] (R : ℝ) : 0 < radius J O R :=
  Region.cap_pos _ (Line.allowance_pos J (highRate_nonneg _) flat_pos.le).le

def background (G : RouteMap V E) (S : Shifts J O) (h : Family M) (l : Levels)
    (U d γ lam g β : ℝ) (w : V → ℂ) (z : E → ℂ) (A : Finset V) (D : Finset E) :=
  exponent M l U d g β A (circuit G S h l U d γ lam w z A D)

variable {G} [Nonempty J] [Nonempty κ]
omit [DecidableEq E] [DecidableEq O] in
theorem assignments (h : Family M) (hl : Matches l U d) (hγ : |γ| ≤ 201/500)
    (hla : |lam| ≤ 2) (hz : ∀ e ∈ D, |(z e).re| ≤ 2)
    (hr : 1 ≤ R) (hw : ∀ v ∈ A, ‖w v‖ ≤ R) (hd : G.Contains A D) :
    Chart h l U d (highRate R) flat A (circuit G S h l U d γ lam w z A D) (load J O) where
  matchL := hl
  pos := highRate_nonneg _
  pos' := flat_pos.le
  pair := by
    rintro (⟨v,p⟩ | ⟨e,o,i⟩)
    · exact internal_ok h hl hγ ((hw _ v.property).trans (by nlinarith)) _ _
    have ht := RouteMap.sup hd e.property
    refine external_ok h hl hγ hla (hz _ e.property) ?_ (G.diff e) i _
    rw [norm_mul,sq]
    exact mul_le_mul (hw _ ht.1) (hw _ ht.2) (norm_nonneg _) (by linarith)
  inside i := by
    rw [circuit_ends]
    cases i with
    | inl p => exact singleton_subset_iff.mpr p.1.property
    | inr p => exact hd _ p.1.property
  unique := hinges_distinct G S h l U d γ lam w z A D
  incident v := by
    simp only [circuit_ends]
    exact hits_degree G A D v

variable [Fintype V]
omit [DecidableEq E] [DecidableEq O] in
theorem controlled (h : Family M) (hl : Matches l U d) (hγ : |γ| ≤ 201/500)
    (hla : |lam| ≤ 2) (hz : ∀ e ∈ D, |(z e).re| ≤ 2)
    (hr : 1 ≤ R) (hw : ∀ v ∈ A, ‖w v‖ ≤ R) (hd : G.Contains A D)
    (hg : 0 ≤ g) (hu : g ≤ radius J O R) (hb : 0 ≤ β) (ht : β*g^2 ≤ 2) :
    StableHeat M A (background G S h l U d γ lam g β w z A D) (target J O) := by
  classical
  exact (assignments S h hl hγ hla hz hr hw hd).stable hg hu hb ht

end Cellar.Wire
end Mol
end Plaquette
