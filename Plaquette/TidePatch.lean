module

public import Plaquette.TideLocal
public import Plaquette.RoseBrief
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Zero extension of the short-block coefficients. -/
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


open Rose Crystal Canopy
variable {T W S X : Type} {e : T ↪ W} {U : Pair T} {a : S → (T ↪ W)} {n d : ℕ}

open Classical in
def patch (e : T ↪ W) (U : Pair T) : Pair W := fun b w =>
  if h : ∃ t, e t = w then U b h.choose else 0

def attach (X : Type) (e : T ↪ W) : X × T ↪ X × W where
  toFun i := (i.1,e i.2)
  inj' := by
    rintro ⟨x,t⟩ ⟨y,u⟩ h
    exact Prod.ext (Prod.mk.inj h).1 (e.injective (Prod.mk.inj h).2)

theorem on_patch (e : T ↪ W) (U : Pair T) (b : Bool) (t : T) :
    patch e U b (e t) = U b t := by
  have h : ∃ u, e u = e t := ⟨t,rfl⟩
  rw [patch,dite_eq_left h,e.injective h.choose_spec]

theorem off_patch {w : W} (h : ∀ t, e t ≠ w) (U : Pair T) (b : Bool) : patch e U b w = 0 := by
  rw [patch,dite_eq_right (not_exists.mpr h)]

theorem from_patch {w : W} {b : Bool} (h : patch e U b w ≠ 0) : ∃ t, e t = w := by
  by_contra hc
  exact h (off_patch (not_exists.mp hc) _ _)

theorem patches_separate (h : ∀ s t, s ≠ t → ∀ i j, a s i ≠ a t j) (U : Pair T) :
    Separate (fun s => patch (a s) U) := by
  intro s t w b c hs ht
  obtain ⟨i,hi⟩ := from_patch hs
  obtain ⟨j,hj⟩ := from_patch ht
  by_contra hn
  exact h s t hn i j (hi.trans hj.symm)

theorem patch_swap {c : W → ℝ} (h : ∀ b i, U (!b) i = c (e i) * U b i) (b : Bool) (w : W) :
    patch e U (!b) w = c w * patch e U b w := by
  by_cases he : ∃ t, e t = w
  · obtain ⟨t,rfl⟩ := he; rw [on_patch,on_patch,h]
  rw [off_patch (not_exists.mp he),off_patch (not_exists.mp he),mul_zero]

end Tide
end Surface
end Plaquette
