module

public import Plaquette.RushInvert
public import Plaquette.RushPhase
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform estimates needed from a family of fermions in the full Fock space. -/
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

def toggle : Equiv.Perm (ι × Bool) where
  toFun p := (p.1,!p.2)
  invFun p := (p.1,!p.2)
  left_inv p := by simp
  right_inv p := by simp

structure Orbit (E : ι × Bool → CM κ) : Prop where
  adj : ∀ i, E (toggle i) = (E i)ᴴ
  norm : ∀ i, ‖E i‖ ≤ 1
  majorana : ∀ i, (E (i,false) + E (i,true)) * (E (i,false) + E (i,true)) = 1
  var : ∀ i, variation E true (E i) ≤ 1

structure Fast (H : CM κ) (E : ι × Bool → CM κ) (K : ℝ) : Prop extends Orbit E where
  herm : H.IsHermitian
  nn : 0 ≤ K
  bound : ∀ i, ‖bracket H (E i)‖ ≤ K
  rate : BoundRate H E K

theorem Orbit.reflected (h : Orbit E) (s : Bool) (X : CM κ) :
    variation E s Xᴴ = variation E s X := by
  rw [variation,variation,← Equiv.sum_comp toggle]
  refine sum_congr rfl fun i _ => ?_
  rw [h.adj,kick_flip,← Matrix.l2_opNorm_conjTranspose (kick s (E i) X)]
  cases s <;> simp only [odd_kick,even_kick,conjTranspose_add,conjTranspose_sub,
    conjTranspose_mul]

variable [Nonempty κ]
theorem Orbit.major_norm (h : Orbit E) (i : ι) : ‖E (i,false) + E (i,true)‖ ≤ 1 := by
  have he : star (E (i,false) + E (i,true)) = E (i,false) + E (i,true) := by
    change (E (i,false) + E (i,true))ᴴ = _
    rw [conjTranspose_add,← h.adj,← h.adj,add_comm];rfl
  have hu := CStarRing.norm_star_mul_self (x:=E (i,false)+E (i,true))
  rw [he,h.majorana,norm_one] at hu
  nlinarith

end Charge
end Plaquette
