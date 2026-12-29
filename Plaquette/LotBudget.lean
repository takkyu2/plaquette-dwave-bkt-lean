module

public import Plaquette.RoutePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer all assumptions in the comparison theorem, with exactly the same constants. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

open Coarse.Choices

theorem packet_budget (hf : Seed.Coat.budget a F) (ha : Big a) :
    Seed.Coat.budget a (packet F) := by
  intro A N
  let f (t : Current n) := |F A t| * bill (rate a) A t
  refine le_trans (sum_le_sum fun u hu => ?_) ((combine_sum A N f
    (fun t => mul_nonneg (abs_nonneg _) (bill_pos ..).le)).trans (hf _ _))
  rw [packet]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (bill_pos ..).le) ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_nonneg (share_nn ..),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (combine_bill (prices ha).1.le u hj) (abs_nonneg _)) (share_nn ..)

theorem packet_fair (h : Fair a x y F H) (ha : Big a) : Fair a x y (packet F) (packet H) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨packet_input h₁,packet_budget h₂ ha,packet_symm h₃,packet_input h₄,
    packet_budget h₅ ha,packet_common h₆⟩

def layer (F : Errors n) (j : Current n) (A : Part n) (u : Current n) :=
  share A j * F A (combine u j)

theorem layer_budget (hf : Seed.Coat.budget a F) (ha : Big a) (j : Current n) :
    Seed.Coat.budget a (fun A u => if j ∈ box A 1 then layer F j A u else 0) := by
  intro A N
  let f (t : Current n) := |F A t| * bill (rate a) A t
  refine le_trans (sum_le_sum fun u hu => ?_) ((combine_sum A N f
    (fun t => mul_nonneg (abs_nonneg _) (bill_pos ..).le)).trans (hf _ _))
  have hp (k : Current n) (_ : k ∈ box A 1) : 0 ≤ share A k * f (combine u k) :=
    mul_nonneg (share_nn ..) (mul_nonneg (abs_nonneg _) (bill_pos ..).le)
  dsimp only
  split
  · rename_i hj
    refine le_trans ?_ (single_le_sum hp hj)
    rw [layer,abs_mul,abs_of_nonneg (share_nn ..),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (combine_bill (prices ha).1.le u hj) (abs_nonneg _)) (share_nn ..)
  simpa using sum_nonneg hp

theorem layer_sum (hf : Seed.Coat.budget a F) (ha : Big a)
    (x y : Site n) (w : Winding) (hj : j ∈ box A 1) :
    Summable fun u : Height.Sector x y w => value a (layer F j) A u.val := by
  simpa only [value,ite_eq_left hj] using (layer_budget hf ha j).value_sum ha x y w A


end Veil
end Plaquette
