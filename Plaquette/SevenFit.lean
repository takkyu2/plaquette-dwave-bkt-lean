module

public import Plaquette.SevenWindow
public import Plaquette.SevenScan
public import Plaquette.SevenTotals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The two integer vectors are opposite ends of a physical d-wave transition.
All estimates hold in the original space and throughout Region. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

structure Fit (A : Op Orb) (v : Vec) (n : ℝ) : Prop where
  charge : diagonal total *ᵥ v = n • v
  low : 1 - 1/10^14 ≤ v ⬝ᵥ v
  high : v ⬝ᵥ v ≤ 1 + 1/10^14
  resid : defect A v ⬝ᵥ defect A v ≤ (1/10^10)^2

variable {U d μ t α : ℝ}

namespace Trial

def six := state sample 3
def eight := state sample 4

theorem all_test (s : Word) : testAt sample 3 s = true ∧ testAt sample 4 s = true := by
  have h := SevenScanComplete s.val (Nat.zero_le _) s.isLt
  simpa only [stable,word,Nat.mod_eq_of_lt s.isLt,Bool.and_eq_true] using h

theorem transition : 0.24162 < eight ⬝ᵥ (pairD *ᵥ six) ∧
    eight ⬝ᵥ (pairD *ᵥ six) < 0.24163 := by
  rw [six,eight,place_pair,amplitude]
  norm_num

theorem defect_size (p : Region U d μ t α) (n : ℕ)
    (a : ∀ s, testAt sample n s = true) (b : state sample n ⬝ᵥ state sample n ≤ 1.1) :
    defect (h U d μ t α) (state sample n) ⬝ᵥ defect (h U d μ t α) (state sample n)
      ≤ (1/10^10)^2 := by
  let v := state sample n
  let w := defect core v
  let z := (h U d μ t α - core) *ᵥ v
  have e : defect (h U d μ t α) v = w + z := by
    dsimp only [w,z,defect]
    rw [sub_mulVec]
    abel
  have c : z ⬝ᵥ z ≤ (5/10^11)^2 * (v ⬝ᵥ v) := act_size p.change (by norm_num) v
  have d : w ⬝ᵥ w ≤ (2/10^12)^2 := small_defect sample n a
  have t := quad_self (w-z)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub] at t
  change v ⬝ᵥ v ≤ 1.1 at b
  change defect _ v ⬝ᵥ defect _ v ≤ _
  rw [e,add_dotProduct,dotProduct_add,dotProduct_add]
  linarith only [c,d,t,b]

theorem fitSix (p : Region U d μ t α) : Fit (h U d μ t α) six 6 where
  charge := by rw [six,place_charge]; norm_num
  low := by rw [six,place_norm,square3]; norm_num
  high := by rw [six,place_norm,square3]; norm_num
  resid := defect_size p 3 (fun s => (all_test s).1) (by rw [place_norm,square3]; norm_num)

theorem fitEight (p : Region U d μ t α) : Fit (h U d μ t α) eight 8 where
  charge := by rw [eight,place_charge]; norm_num
  low := by rw [eight,place_norm,square4]; norm_num
  high := by rw [eight,place_norm,square4]; norm_num
  resid := defect_size p 4 (fun s => (all_test s).2) (by rw [place_norm,square4]; norm_num)

end Trial

namespace Fit
variable {A : Op Orb} {v : Vec} {n : ℝ} (p : Fit A v n)
include p

theorem pos : 0 < v ⬝ᵥ v := by linarith only [p.low]

theorem rayleigh : v ⬝ᵥ (A *ᵥ v) ≤ -12.48866 * (v ⬝ᵥ v) := by
  have b := (cs v (defect A v)).trans (mul_le_mul p.high p.resid (quad_self _) (by norm_num))
  have g : v ⬝ᵥ defect A v ≤ 2/10^10 := by nlinarith only [b]
  rw [defect,dotProduct_sub,dotProduct_smul,smul_eq_mul,star] at g
  linarith only [g,p.low]

end Fit

end Seven
end Plaquette
