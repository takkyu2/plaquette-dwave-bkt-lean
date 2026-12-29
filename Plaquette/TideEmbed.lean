module

public import Plaquette.TideReverse
public import Plaquette.GroveShuffle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Restrict to one family of marks with a disjoint fixed family underneath. -/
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

def index (e : I ↪ J) (r : Fock J) (s : Fock I) := s.map e ∪ r

structure FitsUnder (o : J → ℕ) (e : I ↪ J) (r : Fock J) : Prop where
  fresh : ∀ i, e i ∉ r
  even : ∀ i, signAt o (e i) r = 1

variable {o : J → ℕ} {e : I ↪ J} {r : Fock J} (h : FitsUnder o e r)
include h
omit [Fintype I] [Fintype J]

omit [DecidableEq I] [DecidableEq J] in
theorem FitsUnder.disjoint (s : Fock I) : Disjoint (s.map e) r := by
  refine disjoint_left.mpr fun j hj => ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  exact h.fresh i

theorem FitsUnder.erase (s : Fock I) (i : I) :
    (index e r s).erase (e i) = index e r (s.erase i) := by
  rw [index,index,← erase_map]
  ext j
  by_cases he : j = e i
  · simp [he,h.fresh]
  simp [he]

omit [DecidableEq I] in
theorem FitsUnder.sign (s : Fock I) (i : I) :
    signAt o (e i) (index e r s) = signAt (o ∘ e) i s := by
  rw [← map_sign e,index,Wedge.sign_eq,prod_union (h.disjoint s),← Wedge.sign_eq,
    ← Wedge.sign_eq,h.even,mul_one]

end Tide
end Surface
end Plaquette
