module

public import Plaquette.GraftExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Map every intermediate cell and every microscopic bond of the active chains. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Graft
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Cellar Cellar.Wire Beads
open Harmonic Seed.Coat Arbor
open scoped Matrix.Norms.L2Operator Classical
variable {E D V W ι ρ κ ν J O : Type}

open Track
variable {d n r : ℕ} (p : Placement d n)
def vertex (r : ℕ) : Point d r ↪ Point n r := Arbor.link p.site
def edge (r : ℕ) : Leg d r ↪ Leg n r := Arbor.link p.edge

theorem strip (r : ℕ) :
    Cable.strip (Fin (r+1)) p.area =
      (Cable.strip (Fin (r+1)) (patch d)).map (edge p r) := by
  ext u
  rw [Cable.mem_strip,Placement.area]
  constructor
  · intro h
    obtain ⟨e,he,heq⟩ := mem_map.mp h
    exact mem_map.mpr ⟨(e,u.2),(Cable.mem_strip _).mpr he,Prod.ext heq rfl⟩
  intro h
  obtain ⟨e,he,rfl⟩ := mem_map.mp h
  exact mem_map.mpr ⟨e.1,(Cable.mem_strip _).mp he,rfl⟩

theorem route (hr : 2 ≤ r) :
    Route (layout d hr) (layout n hr) (vertex p r) (edge p r)
      (Cable.strip (Fin (r+1)) (patch d)) := by
  refine ⟨fun _ _ => rfl,?_⟩
  rintro ⟨e,i⟩ he
  have he' : e ∈ patch d := (Cable.mem_strip _).mp he
  change finish (p.edge e,i) = vertex p r (finish (e,i))
  cases i using Fin.lastCases with
  | last =>
    rw [finish_last,finish_last]
    exact Prod.ext (p.step e he').symm rfl
  | cast k =>
    rw [finish_next,finish_next]
    rfl

theorem extend_spread (r : ℕ) (j : Current n) (hj : On p.area j) :
    spread (Fin (r+1)) j = insertFreq (edge p r) (spread (Fin (r+1)) (p.pull j)) := by
  have hu : On ((Cable.strip (Fin (r+1)) (patch d)).map (edge p r))
      (spread (Fin (r+1)) j) := by
    rw [← strip]
    exact fun e he => hj e.1 (mt (Cable.mem_strip _).mpr he)
  exact (insert_local (edge p r) hu).symm

end Graft
end Plaquette
