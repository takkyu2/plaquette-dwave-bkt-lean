module

public import Plaquette.RoseMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The average of the normalized planes is the uniform cell weight in every dimension. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}

def flatLine (n d : ℕ) (A : Pair T) (e : Bool) : Line (Grid n d × T) :=
  fun x => A e x.2 * (volume n d)⁻¹

def signal (φ : Form (Grid n d × T)) (A : Pair T) :=
  φ (act (flatLine n d A false) * act (flatLine n d A false))

omit [Fintype T] [DecidableEq T] in
theorem flat_mean (a : Fin n) (d : ℕ) (A : Pair T) (e : Bool) :
    mean (layers a d A) e = flatLine n d A e := by
  funext x
  simp only [mean,layers,line,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← Finset.mul_sum,
    plane_eval,sum_ite_eq,mem_univ,ite_true,flatLine,Layer.volume_count,area]
  have hp := Nat.zero_lt_of_lt a.isLt
  rw [show length d ^ n = length d ^ (n-1)*length d by rw [← pow_succ,Nat.sub_add_cancel hp],
    mul_inv]
  ring

theorem Test.mean_lower (h : Test φ (layers a d A) B w) (i j : Cycle d) :
    signal φ A ≤ probe φ (layers a d A) i j false + 2*(B*w) := by
  simpa only [flat_mean,signal] using h.average i j false

end Rose
end Surface
end Plaquette
