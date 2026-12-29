module

public import Plaquette.PrismCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The exact low states have equal spin populations. No spin quantum number is assumed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

variable {v : Vec} {A : Op Orb} {r s : ℝ} {z : Vec}

theorem keep (l : Shift v A 0) :
    A * diagonal v = diagonal v * A := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases e : A i j = 0
  · simp [e]
  rw [sub_eq_zero.mp (l i j e),mul_comm]

theorem keep_total : diagonal (nSpin false) + diagonal (nSpin true) = diagonal total := by
  rw [diagonal_add]
  exact congrArg diagonal (funext total_eq).symm

theorem at_level (l : Shift v A s) (q : diagonal v *ᵥ z = r • z) :
    diagonal v *ᵥ (A *ᵥ z) = (r+s) • (A *ᵥ z) := by
  funext i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : A i j = 0
  · simp [e]
  have g := congrFun q j
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at g
  rw [show v i = v j + s by linarith only [l i j e],add_mul,add_mul,mul_left_comm,g,
    mul_left_comm r]

theorem disjoint {w : Vec} (q : diagonal v *ᵥ z = r • z)
    (u : diagonal v *ᵥ w = s • w) (d : r ≠ s) : z ⬝ᵥ w = 0 := by
  have g := symm_dot (show (diagonal v).IsSymm from diagonal_transpose _) z w
  rw [q,u,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at g
  exact (mul_eq_zero.mp (show (r-s)*(z ⬝ᵥ w) = 0 by rw [sub_mul];linarith only [g])).resolve_left
    (sub_ne_zero.mpr d)

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
include u

theorem population (a b : Bool) :
    diagonal (nSpin b) *ᵥ low x y a = half a • low x y a := by
  let w := low x y a
  have l := ground u a
  have j (b : Bool) := line u a (v := diagonal (nSpin b) *ᵥ w)
    (by rw [mulVec_mulVec,keep (spin_shift b U d μ t α),←mulVec_mulVec,show h U d μ t α *ᵥ w =
      E • w from l.eigen,mulVec_smul])
    (by
      have c : diagonal total * diagonal (nSpin b) = diagonal (nSpin b) * diagonal total := by
        rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
        congr 1; funext i; rw [mul_comm]
      rw [mulVec_mulVec,c,←mulVec_mulVec,show diagonal total *ᵥ w = mass a • w from l.charge,
        mulVec_smul])
  obtain ⟨r,hr,e⟩ := spin_line u
  have z : spin.push (diagonal (nSpin false)) = diagonal (nSpin true) :=
    change_count (Equiv.refl _) (Equiv.swap false true) false
  have m := spin.pull_dot (low x y a) (spin.push (diagonal (nSpin false)) *ᵥ low x y a)
  rw [Signed.pull_act,e,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,z,
    ←mul_assoc,mul_mul_mul_comm r,hr,one_mul,show ε a * ε a = 1 by cases a <;> norm_num [ε],
    one_mul] at m
  have g := congrArg (fun v => low x y a ⬝ᵥ v) l.charge
  change low x y a ⬝ᵥ (diagonal total *ᵥ low x y a) = _ at g
  simp only [←keep_total,add_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,l.unit,m] at g
  have o : low x y a ⬝ᵥ (diagonal (nSpin b) *ᵥ low x y a) = half a := by
    cases b <;> try rw [m]
    all_goals cases a <;> norm_num [mass,half] at g ⊢ <;> linarith only [g]
  exact (j b).trans (congrArg (fun t : ℝ => t • low x y a) o)

end Prism

end Seven
end Plaquette
