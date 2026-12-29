module

public import Plaquette.MolLoomGate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport the physical gap to an arbitrary positive state on the doubled space, with no bound on its support. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

variable {μ : Sq (κ × Bool) →ₗ[ℝ] ℝ}

def pull (μ : Sq (κ × Bool) →ₗ[ℝ] ℝ) := μ.comp (realCopy κ).toLinearMap

theorem pull_law (h : Law μ) : Law (pull μ) := by
  have he (X : Sq κ) : pull μ X = μ (realCopy κ X) := rfl
  refine ⟨by rw [he,map_one,h.one],fun X => by rw [he,he,realCopy_tr,h.tr],?_⟩
  intro X hx
  rw [he]
  apply h.pos
  change ∀ y, 0 ≤ y ⬝ᵥ (dbl (liftR X) *ᵥ y)
  rw [← Amplify.twice_op]
  exact (Amplify.twice κ).positive hx

omit [DecidableEq V] in
theorem vertex_gap (h : Family M) (hl : Matches l U d) (hm : Law μ) (v : V) :
    gap * μ (1-realCopy κ (gate h l v)) ≤ μ (realCopy κ (core (M v) l U d)) := by
  have he := core_gap (h.back v) hl (pull_law hm)
  change gap * μ (realCopy κ (1-gate h l v)) ≤ _ at he
  rw [map_sub,map_one] at he
  exact he

omit [DecidableEq V] in
theorem support_gap (h : Family M) (l : Levels) (hm : Law μ) (s : Finset V) :
    μ (1-realCopy κ (gates h l s)) ≤ ∑ v ∈ s, μ (1-realCopy κ (gate h l v)) := by
  have he := pack_high (pull_law hm) (gates_sep h l s) (fun v _ => gate_proj h l v)
  simpa only [pull,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_sub (realCopy κ),
    map_one,gates] using he

variable [Fintype V]

theorem expenses (h : Family M) (hl : Matches l U d) (hm : Law μ) (A : Finset V) :
    ∃ q : V → ℝ, (∀ v, 0 ≤ q v) ∧ gap * (∑ v, q v) ≤ μ (∑ v ∈ A, realCopy κ (core (M v) l U d)) ∧
      ∀ s ⊆ A, μ (1-realCopy κ (gates h l s)) ≤ ∑ v ∈ s, q v := by
  let q := fun v => μ (1-realCopy κ (gate h l v))
  have he (v : V) : 0 ≤ q v := (hm.proj_le (realCopy_proj (gate_proj h l v)).compl).2
  refine ⟨fun v => if v ∈ A then q v else 0,fun v => by dsimp only; split; exact he v; exact le_rfl,?_,?_⟩
  · rw [← sum_filter,filter_mem_eq_inter,univ_inter,Finset.mul_sum,map_sum]
    exact sum_le_sum fun v _ => vertex_gap h hl hm v
  intro s hs
  exact (support_gap h l hm s).trans_eq (sum_congr rfl fun v hv => (ite_eq_left (hs hv)).symm)

end Wire

end Cellar
end Mol
end Plaquette
