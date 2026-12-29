module

public import Plaquette.FrostBlock

/-! Translation and reversal of a row of molecular time bins. -/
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

def active (K m : ℕ) := (List.ofFn (slots (N:=K) m)).flatten

def copyAt (K m : ℕ) (s : Fin R) : Tick K m → Tick (R*K) m :=
  Option.map fun p => (Tide.place s p.1,p.2)

def rev : Tick K m → Tick K m := Option.map fun p => (p.1.rev,p.2.rev)

theorem circle_eq (K m : ℕ) : circle K m = [none] ++ active K m := by
  simp only [circle,film,reel,List.flatMap_def,List.map_cons,times,List.map_ofFn,active,
    List.flatten_cons,Function.comp_def]

theorem order (R K m : ℕ) : circle (R*K) m = [none] ++
    Tide.series (copyAt K m) (active K m) (List.finRange R) := by
  rw [circle_eq,active,Tide.rows (R:=R) (m:=K),Tide.series,List.flatMap_def,List.flatten_flatten]
  simp only [List.map_map,Function.comp_def,List.flatMap_def,active,List.map_flatten,
    List.map_ofFn,slots,copyAt,Option.map_some]

theorem member {z : Tick K m} (hz : z ∈ active K m) : ∃ u i, z = some (u,i) := by
  obtain ⟨v,hv,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact ⟨u,i,rfl⟩

omit [Fintype κ] [DecidableEq κ] in
theorem reflected {H : Sq κ} (hh : H.IsSymm) (β δ : ℝ) (K m : ℕ) :
    Tide.Clock (Tide.stage H (durationAt β δ)) (active K m) rev where
  mirror := by
    simp only [active,List.reverse_flatten,List.map_ofFn,Tide.backwards,List.map_flatten,
      Function.comp_def,slots,rev,Option.map_some]
  self z := by
    cases z <;> simp [Tide.stage,durationAt,rev,transpose_smul,hh.eq]

variable (l : Levels) (δ : ℝ) (v : X → Station ι)
omit [Fintype X] [DecidableEq X] in
theorem off (N m : ℕ) : Tide.Off (ink (N:=N) (m:=m) l δ v) [none] := by
  intro z hz i b
  obtain rfl := List.mem_singleton.mp hz
  simp [ink,pen,tag,Bins.mark]

end Mol.Dimer.Fold.Frost
end Plaquette
