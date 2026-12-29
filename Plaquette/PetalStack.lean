module

public import Plaquette.PetalFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The point group acts exactly on stacks of four-site plaquettes in every volume. -/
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

open Crystal Mirror
variable (b : Bool) (δ g : ℝ) (x : Grid n d)

theorem site_image :
    moveBy (relabel n d N b) (Crystal.home (squares N δ g) x) =
      Crystal.home (squares N δ g) x := by
  rw [Crystal.home,map_add,map_sum,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Fintype.sum_equiv ((Equiv.refl (Fin N)).prodCongr (turn b))
    rintro ⟨a,i⟩
    simp only [squares,hub,map_add,map_sub,map_mul,map_smul,occupation,slot_at]
    rfl
  apply Fintype.sum_equiv (face N b)
  intro i
  rw [map_smul,amp,edge_image]

theorem neighbor (i : Fin n) :
    moveBy (relabel n d N b) (Crystal.near (Tile N) g i x) = Crystal.near (Tile N) g i x := by
  rw [Crystal.near,map_sum]
  apply Fintype.sum_equiv (tile N b)
  intro v
  rw [map_smul,mapCorr]
  rfl

theorem stack (n d N : ℕ) :
    moveBy (relabel n d N b) (plain (squares N δ g) g n d) = plain (squares N δ g) g n d := by
  simp only [plain,map_neg,map_add,map_sum,site_image,neighbor]

theorem average (N : ℕ) :
    moveBy (relabel n d N b) (totalPair N x) = parity b • totalPair N x := by
  rw [totalPair,map_smul,map_sum]
  simp only [bond_at]
  rw [← Finset.smul_sum,smul_comm]

end Solid
end Iris
end Plaquette
