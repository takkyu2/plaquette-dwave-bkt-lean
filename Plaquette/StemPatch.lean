module

public import Plaquette.StemPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Marked coefficients satisfy the same consistency rule as their unmarked counterparts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

variable (k : Placement d n) {w : Mark d} {G : Errors d}

theorem pull_jump (hw : w ∈ available D (patch d)) (e : Bond d) :
    jump D (place k w) (k.edge e) = jump D w e := by
  rw [jump,jump,sum_at,sum_at]
  refine sum_congr rfl fun i hi => ?_
  rw [push_ray k hw (Nat.le_of_lt_succ (mem_range.mp hi))]
  have he : (place k w).2.2 = w.2.2 := by change (false ^^ w.2.2) = _;simp
  simp [Pi.single_apply,k.edge.injective.eq_iff,he]

theorem pull_shift {W : Group d} (hw : W ⊆ available D (patch d)) (j : Current n) :
    k.pull (j + shift D (W.map (place k))) = k.pull j + shift D W := by
  funext e
  simp only [Placement.pull,Function.comp_apply,Pi.add_apply,shift,sum_map,sum_at]
  exact congrArg (_ + ·) (sum_congr rfl fun p hp => pull_jump k (hw hp) e)

theorem consistent (hc : Consistent G F) (D : ℕ) (t : ℝ) :
    Consistent (addPaths D G t) (addPaths D F t) := by
  intro k j hj
  refine reindex _ (place_active k D) ?_
  intro W hw
  have hm : W.map (place k) ⊆ available D k.area := by
    rw [place_active]
    exact map_subset_map.mpr hw
  rw [hc _ _ (move_on hj hm),pull_shift k hw]

end Stem
end Plaquette
