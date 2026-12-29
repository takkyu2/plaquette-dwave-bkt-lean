module

public import Plaquette.SquareSlots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The actual square-plaquette electron sources on the thermal circle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

variable (σ : X → Fin M → Orb → ι)
omit [Fintype X] [DecidableEq X] in
theorem series (R m : ℕ) (β : ℝ) :
    Tide.Series (code σ) (width β) (reel (R*m)) (code σ) (width β) (active m)
      (fun s => Tide.attach X (move M m s)) (copyAt m) [none] where
  order := order R m
  diff s t h i j he := separate M m s t h i.2 j.2 (congrArg Prod.snd he)
  gap s z hz i b := off σ _ z hz _ b
  away s t h := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    rintro ⟨y,k,j,q,r⟩ b
    simp [code,track,Tide.attach,move,copyAt,Tide.place_iff,Ne.symm h]
  time := time β
  mark := by
    intro s z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    rintro ⟨y,k,j,q,r⟩ b
    simp [code,track,Tide.attach,move,copyAt]

end SquareBlock
end Surface
end Plaquette
