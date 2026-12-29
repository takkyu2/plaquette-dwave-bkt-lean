module

public import Plaquette.PrismCentral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Each number line in the ground space has dimension one. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def low (x y : Vec) (a : Bool) := if a then y else x
def mass (a : Bool) : ℝ := if a then 8 else 6
def half (a : Bool) : ℝ := if a then 4 else 3

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
include u

theorem ground (a : Bool) : Ground (h U d μ t α) (low x y a) (mass a) E := by
  cases a
  · exact u.six
  · exact u.eight

theorem line (a : Bool) {v : Vec} (e : h U d μ t α *ᵥ v = E • v)
    (c : diagonal total *ᵥ v = mass a • v) :
    v = (low x y a ⬝ᵥ v) • low x y a := by
  have l := ground u a
  let w := v - (low x y a ⬝ᵥ v) • low x y a
  have ew : h U d μ t α *ᵥ w = E • w := by
    unfold w
    rw [mulVec_sub,e,mulVec_smul,l.eigen,smul_comm,←smul_sub]
  have cw : diagonal total *ᵥ w = mass a • w := by
    unfold w
    rw [mulVec_sub,c,mulVec_smul,l.charge,smul_comm,←smul_sub]
  have n : low x y a ⬝ᵥ w = 0 := by
    simp [w,dotProduct_sub,dotProduct_smul,l.unit]
  have q := charge_orth (ground u (!a)).charge cw
    (by cases a <;> norm_num [mass])
  have g : (E + 0.0116)*(w ⬝ᵥ w) ≤ w ⬝ᵥ (h U d μ t α *ᵥ w) := by
    cases a
    · exact u.toCouple.gap w n q
    · exact u.toCouple.gap w q n
  rw [ew,dotProduct_smul,smul_eq_mul] at g
  exact sub_eq_zero.mp (show w = 0 from dotProduct_self_eq_zero.mp
    (le_antisymm (by linarith only [g]) (quad_self w)))

abbrev Turn := Signed (Fock Orb) (Fock Orb)

theorem image (a b : Bool) (s : Turn) (k : s.push (h U d μ t α) = h U d μ t α)
    (c : s.push (diagonal total) *ᵥ low x y a = mass b • low x y a) :
    ∃ r : ℝ, r*r = 1 ∧ s.pull (low x y a) = r • low x y b := by
  have e := line u b (s.pull_mode (by rw [k,(ground u a).eigen])) (s.pull_mode c)
  refine ⟨_,?_,e⟩
  have q := s.pull_dot (low x y a) (low x y a)
  rw [e,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    (ground u a).unit,(ground u b).unit,mul_one] at q
  exact q

theorem ph_line (a : Bool) :
    ∃ r : ℝ, r*r = 1 ∧ particleHole.pull (low x y a) = r • low x y (!a) := by
  refine image u a (!a) _ (ph ..) ?_
  rw [ph_total,sub_mulVec,smul_mulVec,one_mulVec,(ground u a).charge,←sub_smul]
  cases a <;> norm_num [mass]

end Prism

end Seven
end Plaquette
