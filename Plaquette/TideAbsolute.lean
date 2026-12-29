module

public import Plaquette.TideAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Reducing arbitrary tag sets to a trace with all odd marks present. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


open Grove
theorem absolute [Nonempty κ] {H : α → Sq κ} {l : List α} {F : I → Duo κ α} {P Z : ℝ}
    (hz : 0 < Z)
    (h : ∀ (X : Type) [Fintype X] [DecidableEq X] (u : X → I × Bool) (o : X → ℕ),
      |(jets H o (Grove.duo F ∘ u) l univ).trace| ≤ P ^ Fintype.card X * Z) :
    Crystal.Canopy.Absolute H l F (P^2) Z where
  cost := sq_nonneg _
  part := hz
  bound s := by
    let e : s ↪ I := Function.Embedding.subtype _
    have he : univ.map e = s := by ext i; simp [e]
    rw [moment,← he,packet_map,packet]
    have hb : Grove.both (univ : Fock s) = univ := by ext; simp [Grove.both]
    rw [hb]
    have hx := h (s × Bool) (fun i => (e i.1,i.2)) (Grove.rank Plaquette.order)
    simp only [card_map,card_univ,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,
      ← pow_mul, Nat.mul_comm 2] at hx ⊢
    exact hx

end Tide
end Surface
end Plaquette
