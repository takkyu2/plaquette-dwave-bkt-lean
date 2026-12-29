module

public import Plaquette.RushSet
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Construct the exact charge identity data for any finite Gibbs exponent with a summed rate bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

def front (K : ℝ) (H : CM κ) (E : ι × Bool → CM κ) (i : ι × Bool) :=
  smooth (width K) 0 H (E i)
def rear (K : ℝ) (H : CM κ) (E : ι × Bool → CM κ) (i : ι × Bool) :=
  smooth (width K) (width K)⁻¹ H (E i)

variable [Nonempty κ]
theorem Fast.pick (h : Fast H E K) (i : ι) :
    ∃ Y, (front K H E (i,false) + front K H E (i,true))*Y = 1 ∧ Modest E (ceiling K) Y := by
  have hh (s) : ‖front K H E (i,s) - E (i,s)‖ ≤ 1/8 := almost h.herm h.nn (h.bound _)
  have hx : ‖front K H E (i,false) + front K H E (i,true) - (E (i,false)+E (i,true))‖ ≤ 1/4 := by
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add (hh _) (hh _)).trans (by norm_num))
  obtain ⟨Y,h₁,h₂,hy⟩ := undo (h.majorana i) (h.major_norm i) hx
  refine ⟨Y,h₁,hy.trans (costs K).1,(inverse_cost h₁ h₂ hy).trans ?_⟩
  have hv := (var_add E true (front K H E (i,false)) (front K H E (i,true))).trans
    (add_le_add (h.saved (i,false) 0).2 (h.saved (i,true) 0).2)
  linarith only [hv,(costs K).2.2.1]

theorem Fast.kit (h : Fast H E K) :
    ∃ C, Kit H E (front K H E) (rear K H E) C (ceiling K) := by
  choose C he hc using h.pick
  obtain ⟨hu,h₁,h₂,h₃⟩ := costs K
  refine ⟨C,h.toOrbit,by linarith,?_,?_,hc,he,
    fun i => bridge h.herm (width_pos h.nn) (E i),?_⟩
  · intro i
    obtain ⟨ha,hb⟩ := h.saved i 0
    norm_num at ha
    exact ⟨ha.trans (by linarith),hb.trans (by linarith)⟩
  · intro i
    obtain ⟨ha,hb⟩ := h.saved i (width K)⁻¹
    exact ⟨ha.trans h₁,hb.trans h₃⟩
  intro X
  exact (moved_cost h.herm h.rate h.nn (width_pos h.nn) (width K)⁻¹ false X).trans
    (mul_le_mul_of_nonneg_right h₃ (var_nn ..))

end Charge
end Plaquette
