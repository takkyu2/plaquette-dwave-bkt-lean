module

public import Plaquette.DuoCuts
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniformly weighted internal edges and their full first commutator. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

variable {l : Levels} {U d : ℝ}
open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Intra
open Duo
variable {e f : J × J}
abbrev left (i : J × J) : Tag J := (false,i.1)
abbrev right (i : J × J) : Tag J := (true,i.2)

def unitJ (J : Type) [Fintype J] := Real.sqrt (pop J)⁻¹
theorem unit_sq (J : Type) [Fintype J] : unitJ J * unitJ J = (pop J)⁻¹ :=
  Real.mul_self_sqrt (by unfold pop;positivity)

theorem unit_cost (J : Type) [Fintype J] [Nonempty J] : |unitJ J| ≤ 1 := by
  have hh : 1 ≤ pop J := by unfold pop; exact_mod_cast Fintype.card_pos (α:=J)
  rw [unitJ,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hh)

omit [Fintype J] [DecidableEq J] in
theorem split (hb : Back M) (e : J × J) : Apart (M (left e)) (M (right e)) :=
  hb (by simp [left,right])

variable (M l U d)
def blade (e : J × J) := rotor (M (left e)) (M (right e)) l U d
def port (e : J × J) := hop2 (M (left e)) (M (right e))
def extra (γ : ℝ) (e : J × J) := tax (M (left e)) (M (right e)) l U d γ
def halfPort (e : J × J) := midway (M (left e)) (M (right e)) l
def toll (e : J × J) := crossing (M (left e)) (M (right e)) l

def S := unitJ J • ∑ e, blade M l U d e
def T := unitJ J • ∑ e, port M e
def V (γ : ℝ) := (pop J)⁻¹ • ∑ e, extra M l U d γ e
def trueH (γ g : ℝ) := core M l U d + g • T M + g^2 • V M l U d γ
def exact (γ g β : ℝ) := (-β) • trueH M l U d γ g

variable {M l U d}
theorem blade_lie (hb : Back M) (hl : Matches l U d) (e : J × J) :
    lie (blade M l U d e) (core M l U d) = -toll M l e := by
  have he : lie (blade M l U d e) (core M l U d) =
      ∑ i ∈ ({left e,right e} : Finset (Tag J)), lie (blade M l U d e) ((M i).atSite (base l U d)) := by
    rw [core,lie_last]
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    exact lie_eq_zero (rotor_far (split hb e) hl (hb hi.1) (hb hi.2) _).symm
  rw [he,sum_pair (by simp [left,right]),← lie_add]
  exact first_lie (split hb e) hl

theorem total_lie (hb : Back M) (hl : Matches l U d) :
    lie (S M l U d) (core M l U d) = unitJ J • ∑ e, -toll M l e := by
  rw [S,lie_scale,lie_first]
  simp only [blade_lie hb hl]

theorem first (hb : Back M) (hl : Matches l U d) :
    (T M + lie (S M l U d) (core M l U d)) * (board hb l).full.P = 0 := by
  rw [total_lie hb hl,T,← smul_add,← sum_add_distrib,Matrix.smul_mul,Finset.sum_mul]
  rw [sum_eq_zero,smul_zero]
  exact fun e _ => edge_first (split hb e) l (full_gate hb l _) (full_gate hb l _)

theorem average (hb : Back M) (hl : Matches l U d) :
    T M + (1/2:ℝ) • lie (S M l U d) (core M l U d) =
      unitJ J • ∑ e, halfPort M l e := by
  rw [total_lie hb hl,T,smul_comm (1/2:ℝ),← smul_add,smul_sum,← sum_add_distrib]
  simp only [halfPort,midway,port,toll,smul_neg,sub_eq_add_neg]

end Intra

end Cellar
end Plaquette
