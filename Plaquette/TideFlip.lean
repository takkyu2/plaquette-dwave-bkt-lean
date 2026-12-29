module

public import Plaquette.TideBoth
public import Plaquette.TidePositive
public import Plaquette.BinCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Time reversal of a complete block, including the pair fields. -/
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
open Rose
variable {Z : ℝ} {G : J → Duo κ α} {e g : I ↪ J}

open Crystal
variable {S : Type} {d : ℕ} {φ : Form J} {V : S → Planes J d}
    {U : Planes I d} {E : I → I → Sq κ} {f : S → (I ↪ J)}

def back (ρ : α → α) (D : Duo κ α) : Duo κ α := fun b z => (D b (ρ z))ᵀ

def entry (H : α → Sq κ) (l : List α) (F : I → Duo κ α) (i j : I) :=
  pair H l (F i) (F j)

def Parity (ρ : α → α) (F : I → Duo κ α) (u : Line I) (r : ℝ) :=
  ∀ y : Duo κ α → Sq κ, Test y →
    ∑ i, u i • y (back ρ (F i)) = r • ∑ i, u i • y (F i)

structure Clock (H : α → Sq κ) (l : List α) (ρ : α → α) : Prop where
  mirror : l.reverse = l.map ρ
  self : ∀ z, (H (ρ z))ᵀ = H z

variable {ρ : α → α}

omit [Fintype I] [DecidableEq I] in
theorem entry_tr [Nonempty κ] (hc : Clock H l ρ) (F : I → Duo κ α) (i j : I) :
    (entry H l F i j)ᵀ = pair H l (back ρ (F i)) (back ρ (F j)) := by
  rw [entry,pair_tr,hc.mirror,pair,jets_map]
  have he : (fun k z => four (tr (F i)) (tr (F j)) k (ρ z)) =
      four (back ρ (F i)) (back ρ (F j)) := by
    funext k
    fin_cases k <;> rfl
  simp only [hc.self,he,pair]

end Tide
end Surface
end Plaquette
