module

public import Plaquette.FrostSlots

/-! Factorization of the full electronic list into disjoint copies. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (l : Levels) (δ : ℝ) (v : X → Station ι)
omit [Fintype X] [DecidableEq X] in
theorem series (R K m : ℕ) (β : ℝ) :
    Tide.Series (ink l δ v) (durationAt β δ) (circle (R*K) m) (ink l δ v)
      (durationAt β δ) (active K m) (fun s => Tide.attach X (move K m s)) (copyAt K m) [none] where
  order := order R K m
  diff s t h i j he := separate K m s t h i.2 j.2 (congrArg Prod.snd he)
  gap s z hz i b := off l δ v _ _ z hz _ b
  away s t h := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,i,rfl⟩ := member hw
    rintro ⟨x,j,q,k,a⟩ b
    simp [ink,pen,tag,Bins.mark,Tide.attach,move,copyAt,Tide.place_iff,Ne.symm h]
  time := by
    intro s z hz
    obtain ⟨u,i,rfl⟩ := member hz
    rfl
  mark := by
    intro s z hz
    obtain ⟨u,i,rfl⟩ := member hz
    rintro ⟨x,j,q,k,a⟩ b
    simp [ink,pen,tag,Bins.mark,Tide.attach,move,copyAt]

end Mol.Dimer.Fold.Frost
end Plaquette
