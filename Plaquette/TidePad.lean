module

public import Plaquette.TideCollision
public import Plaquette.BinSeparate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Isolating an inserted block and its unmarked neighbours. -/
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
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

def Off (F : I → Duo κ α) (u : List α) := ∀ z ∈ u, ∀ i b, F i b z = 0

omit [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] in
theorem Off.append {u v : List α} (h : Off F u) (g : Off F v) : Off F (u ++ v) := by
  intro z hz; exact (List.mem_append.mp hz).elim (h z) (g z)

variable [Nonempty κ]

theorem pad (H : α → Sq κ) {F : I → Duo κ α} {u v : List α} (l : List α)
    (hu : Off F u) (hv : Off F v) (s : Fock I) :
    packet H (u ++ (l ++ v)) F s =
      bareProduct H u * (packet H l F s * bareProduct H v) := by
  have hi := jets_idle H (Grove.rank order) (duo F) v (fun z hz i => hv z hz i.1 i.2)
  rw [packet,jets_before H _ _ u _ (fun z hz i => hu z hz i.1 i.2),
    jets_right H _ _ _ _ _ hi,rightEnd_apply]
  rfl

theorem pad_head (H : α → Sq κ) {F : I → Duo κ α} {u : List α} (l : List α)
    (hu : Off F u) (s : Fock I) :
    packet H (u ++ l) F s = bareProduct H u * packet H l F s := by
  exact jets_before H _ (duo F) u l (fun z hz i => hu z hz i.1 i.2) _

omit [Fintype I] [DecidableEq I] in
theorem pad_pair (H : α → Sq κ) {F : I → Duo κ α} {u v : List α} (l : List α)
    (hu : Off F u) (hv : Off F v) (i j : I) :
    pair H (u ++ (l ++ v)) (F i) (F j) =
      bareProduct H u * (pair H l (F i) (F j) * bareProduct H v) := by
  have hh {s : List α} (hs : Off F s) : ∀ z ∈ s, ∀ k, four (F i) (F j) k z = 0 := by
    intro z hz k
    fin_cases k <;> first | exact hs z hz i false | exact hs z hz i true |
      exact hs z hz j false | exact hs z hz j true
  have hi := jets_idle H Fin.val (four (F i) (F j)) v (hh hv)
  rw [pair,jets_before H _ _ u _ (hh hu),jets_right H _ _ _ _ _ hi,rightEnd_apply]
  rfl

end Tide
end Surface
end Plaquette
