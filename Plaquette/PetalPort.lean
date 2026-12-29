module

public import Plaquette.PetalTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Both ends of an antisymmetric channel acquire the same orientation sign. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Twin
open Spec.Dimer
open Spec.Crystal (Grid)
open scoped Plaquette.Seven
variable (b : Bool) (u : Index n d) (x : Grid n d)

def ports : Equiv.Perm Port :=
  (exchange.prodCongr (Equiv.refl Bool)).sumCongr (Seven.orbital (sites b))

theorem mode_at (q : Bool) (a : Orb) :
    moveBy (across b n d) (op u q a) =
      op (other n d u) q (Seven.orbital (sites b) a) := by
  cases q <;> simp only [op,Bool.false_eq_true,ite_false,ite_true,transposeBy,create_at]

theorem arm_at (a j s : Bool) :
    Seven.orbital (sites b) (slot (Spec.Dimer.tip a j) s) =
      slot (Spec.Dimer.tip (!a) (xor j (b && a))) s := by
  have he : sites b (Spec.Dimer.tip a j) = Spec.Dimer.tip (!a) (xor j (b && a)) := by revert b a j;decide
  change Seven.orbital (sites b) (Seven.slot (Spec.Dimer.tip a j) s) = Seven.slot (Spec.Dimer.tip (!a) (xor j (b && a))) s
  rw [Seven.orbital_slot,he]

def tilt (b : Bool) (p : Port) : ℝ :=
  match p with
  | .inl a => if b && a.1 then -1 else 1
  | .inr _ => 1

theorem port_at (p : Port) (q : Bool) :
    moveBy (across b n d) (port u p q) =
      tilt b p • port (other n d u) (ports b p) q := by
  rcases p with ⟨a,s⟩|a
  · have he : ports b (.inl (a,s)) = .inl (!a,s) := rfl
    rw [he]
    simp only [port,map_sub,mode_at,arm_at,tilt]
    cases b <;> cases a <;> simp
  rw [show tilt b (.inr a) = 1 by rfl,one_smul]
  exact mode_at b u q a

theorem cross_at (v : Index n d) (p : Port) :
    moveBy (across b n d) (crossing u v p) =
      crossing (other n d u) (other n d v) (ports b p) := by
  have he : tilt b p * tilt b p = 1 := by
    rcases p with ⟨a,s⟩|a
    · cases b <;> cases a <;> norm_num [tilt]
    simp [tilt]
  simp only [crossing,map_sub,map_mul,port_at,smul_mul_assoc,mul_smul_comm,smul_smul,he,one_smul]

theorem tunnel_at (v : Index n d) (ξ : ℝ) :
    moveBy (across b n d) (tunnel u v ξ) =
      tunnel (other n d u) (other n d v) ξ := by
  rw [tunnel,map_sum,tunnel]
  apply Fintype.sum_equiv (ports b)
  intro p
  have he : weight ξ (ports b p) = weight ξ p := by cases p <;> rfl
  rw [he,map_smul,cross_at]

end Twin
end Solid
end Iris
end Plaquette
