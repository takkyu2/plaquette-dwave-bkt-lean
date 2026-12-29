module

public import Plaquette.RegionLie
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extensive input bounds and local commutator radii. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Beads.Region
open Matrix NormedSpace Tensor Plaquette.Lattice Filter Topology
open scoped Matrix.Norms.L2Operator

variable {V E κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
  {A : Finset V} {s : E → Finset V} {d : ℕ} {M N g β : ℝ}

namespace Control
variable {G : Terms V E κ} (h : Control G A s d M N)
include h

theorem radius : Radius G.Z (2*d) M := by
  refine ⟨h.pos,fun i => (h.size i).1,fun i => ⟨contact s i,h.near i,?_⟩⟩
  exact fun j hj => (h.distant i j (not_near.mp hj)).1.symm

omit [DecidableEq E] in
theorem core_ext : Ext G.Z (2*d) (G.base A) (A.card * ((d+1:ℝ)*M)) := by
  refine (Ext.sum A G.core (fun _ => M) ?_).relax ?_
  · intro v _
    refine .single (U:=incident univ s v) ?_ ((h.fan v).trans (by omega)) (h.core v)
    exact fun i hi => h.away i v (fun k => hi (mem_incident.mpr ⟨mem_univ _,k⟩))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.pos (by simp)) (by positivity)

theorem countM {a : ℝ} (ha : 0 ≤ a) :
    Fintype.card E*a ≤ A.card * ((d+1:ℝ)*a) := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ha
  exact (show (Fintype.card E:ℝ) ≤ A.card*d by exact_mod_cast h.count).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem interaction_ext (X : E → Sq κ) (hx : ∀ i, ‖X i‖ ≤ M)
    (hc : ∀ i j, Disjoint (s i) (s j) → Commute (G.Z i) (X j)) :
    Ext G.Z (2*d) (∑ i, X i) (A.card * ((d+1:ℝ)*M)) := by
  refine (Ext.sum univ X (fun _ => M) ?_).relax ?_
  · intro i _
    exact .single (U:=contact s i) (fun j hj => hc j i (not_near.mp hj).symm)
      (h.near i) (hx i)
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact h.countM h.pos

theorem T_ext : Ext G.Z (2*d) (∑ i, G.T i) (A.card * ((d+1:ℝ)*M)) :=
  h.interaction_ext G.T (fun i => (h.size i).2.1) (fun i j he => (h.distant i j he).2.1)

theorem level_ext : Ext G.Z (2*d) (∑ i, G.level i) (A.card * ((d+1:ℝ)*M)) :=
  h.interaction_ext G.level (fun i => (h.size i).2.2.2.1) (fun i j he => (h.distant i j he).2.2.2)

theorem shift_cost : ‖G.shift‖ ≤ A.card * ((d+1:ℝ)*M) :=
  (sum_norm fun i => (h.size i).1).trans (h.countM h.pos)

theorem low_cost : ‖∑ i, G.low i‖ ≤ A.card * ((d+1:ℝ)*N) :=
  (sum_norm fun i => (h.size i).2.2.2.2.2).trans (h.countM h.pos')

theorem W_cost : ∑ i, ‖G.W i‖ ≤ A.card * ((d+1:ℝ)*fee d M) := by
  refine (sum_le_sum fun i _ => h.second_cost i).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact h.countM h.fee_nn

end Control

end Beads.Region
end Plaquette
