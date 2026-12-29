module

public import Plaquette.IrisSquare
public import Plaquette.Crystal64
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The exterior-power action of a permutation on a crystal and its d-wave observables. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def moveBy (p : ι ≃ ι) : Op ι →ₐ[ℝ] Op ι :=
  (Wedge.change p order order).push

theorem faithful (p : ι ≃ ι) : Function.Injective (moveBy p) :=
  Signed.injective (Wedge.change p order order)

theorem transposeBy (p : ι ≃ ι) (A : Op ι) :
    moveBy p Aᵀ = (moveBy p A)ᵀ := Signed.push_transpose _ _

theorem creation (p : ι ≃ ι) (i : ι) :
    moveBy p (create order i) = create order (p i) :=
  Wedge.up p order_injective order_injective _

theorem occupation (p : ι ≃ ι) (i : ι) :
    moveBy p (number i) = number (p i) := by
  rw [← occupancy order,← occupancy order,map_mul,transposeBy,creation]

theorem hopping (p : ι ≃ ι) (i j : ι) :
    moveBy p (hop order i j) = hop order (p i) (p j) := by
  rw [hop,map_mul,transposeBy,creation,creation,hop]

theorem dimer (p : ι ≃ ι) (u v : Fin 4 → Bool → ι) (b : Bool)
    (hu : ∀ i s, p (u i s) = v (action b i) s) :
    moveBy p (D order u) = parity b • D order v := by
  rw [← d_character]
  simp only [D,map_smul,map_sum,singlet,map_add,map_mul,creation,hu]

open Crystal

def sharp : (Fin 4 × Bool) ≃ Local.Orb :=
  Equiv.ofBijective (Function.uncurry Local.slot)
    (by rw [Fintype.bijective_iff_injective_and_card]; exact ⟨Local.slot_injective,by simp⟩)

def lift (b : Bool) : Local.Orb ≃ Local.Orb :=
  (sharp.symm.trans ((turn b).prodCongr (Equiv.refl _))).trans sharp

theorem lift_at (b : Bool) (i : Fin 4) (s : Bool) :
    lift b (Local.slot i s) = Local.slot (turn b i) s := by
  change sharp (((turn b).prodCongr (Equiv.refl Bool)) (sharp.symm (sharp (i,s)))) =
    sharp (turn b i,s)
  rw [Equiv.symm_apply_apply]
  rfl

def tile (N : ℕ) (b : Bool) : Tile N ≃ Tile N :=
  (Equiv.refl _).prodCongr (lift b)

def relabel (n d N : ℕ) (b : Bool) : Modes n d (Tile N) ≃ Modes n d (Tile N) :=
  (Equiv.refl _).prodCongr (tile N b)

theorem slot_at (b : Bool) (x : Grid n d) (a : Fin N) (i : Fin 4) (s : Bool) :
    relabel n d N b (x,a,Local.slot i s) = (x,a,Local.slot (turn b i) s) :=
  congrArg (fun j => (x,a,j)) (lift_at b i s)

theorem bond_at (b : Bool) (x : Grid n d) (a : Fin N) :
    moveBy (relabel n d N b) (Crystal.pair x a) = parity b • Crystal.pair x a :=
  dimer _ _ _ _ (fun i s => by rw [slot_at,turn_at])

end Solid
end Iris
end Plaquette
