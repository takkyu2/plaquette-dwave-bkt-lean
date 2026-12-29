module

public import Plaquette.SquareBlock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Subdivision of the square time list, without changing its total duration. -/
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

def active (m : ℕ) : List (Clock m) := List.ofFn some

def copyAt (m : ℕ) (s : Fin R) : Clock m → Clock (R*m) := Option.map (Tide.place s)

def rev : Clock m → Clock m := Option.map Fin.rev

theorem order (R m : ℕ) : reel (R*m) = [none] ++
    Tide.series (copyAt m) (active m) (List.finRange R) := by
  rw [reel,Tide.rows (R:=R) (m:=m)]
  simp [Tide.series,active,List.map_ofFn,copyAt,Function.comp_def]

theorem time (β : ℝ) (s : Fin R) (z : Clock m) (hz : z ∈ active m) :
    width β (copyAt m s z) = width β z := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem reflected {K : Sq ι} (hk : K.IsSymm) (β : ℝ) (m : ℕ) :
    Tide.Clock (Tide.stage K (width β)) (active m) rev where
  mirror := by simp [active,Tide.backwards,List.map_ofFn,rev,Function.comp_def]
  self z := by
    cases z <;> simp [Tide.stage,width,rev,transpose_smul,hk.eq]

variable (σ : X → Fin M → Orb → ι)
omit [Fintype X] [DecidableEq X] in
theorem off (N : ℕ) : Tide.Off (code (N:=N) σ) [none] := by
  intro z hz i b
  obtain rfl := List.mem_singleton.mp hz
  simp [code,track]

end SquareBlock
end Surface
end Plaquette
