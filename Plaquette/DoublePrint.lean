module

public import Plaquette.Bookends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Summing the four charge and orbital choices in each of two marked intervals. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror Local
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable {N : ℕ}


def tint (q : Bool) := polarity q / (16*Plaquette.Lattice.strength)

theorem tint_le (q : Bool) : |tint q| ≤ 1 := by
  have h := strength_floor
  have hh : |polarity q| = 1 := by cases q <;> norm_num [polarity]
  rw [tint,abs_div,hh,abs_of_pos (show 0 < 16*Plaquette.Lattice.strength by linarith),
    div_le_iff₀ (by linarith)]
  linarith

def printAt (H : Sq κ) (F : Channels κ) (q k : Bool) :=
  twoHeat ((-80:ℝ) • H) (stripePair F q k)

omit [Nonempty κ] in
theorem unit_print (H : Sq κ) (F : Channels κ) :
    Plaquette.Lattice.strength⁻¹ • shot H F =
      ∑ q, ∑ k, tint q • printAt H F q k := by
  simp only [shot,paired,Finset.smul_sum,smul_smul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
  simp only [printAt,tint,div_eq_mul_inv,mul_inv]
  congr 1; ring

def stencil (H : Sq κ) (β : ℝ) (i j : Fin N) (F G : Channels κ)
    (q k r s : Bool) :=
  quartet (Surface.thermal H β) (reel N) (tagged i (stripePair F q k)) (tagged j (stripePair G r s))

def readings (H : Sq κ) (β : ℝ) (i j : Fin N) (F G : Channels κ) :=
  (∑ q, ∑ k, ∑ r, ∑ s, tint q * tint r * stencil H β i j F G q k r s) / partition H β

theorem flip_pair_sum (X : Bool → Bool → Bool → Bool → ℝ) :
      (∑ q, ∑ k, ∑ r, ∑ s, X q k r s) = ∑ r, ∑ s, ∑ q, ∑ k, X q k r s := by
    simpa only [Fintype.sum_prod_type] using
      (sum_comm (s := univ) (t := univ)
        (f := fun a b : Bool × Bool => X a.1 a.2 b.1 b.2))

omit [Nonempty κ] in
theorem around_sums (H : Sq κ) (β t : ℝ) (F G : Channels κ) :
    around H β t (Plaquette.Lattice.strength⁻¹ • shot H F) (Plaquette.Lattice.strength⁻¹ • shot H G) =
      ∑ q, ∑ k, ∑ r, ∑ s, tint q * tint r *
        around H β t (printAt H F q k) (printAt H G r s) := by
  rw [unit_print,unit_print,around]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    trace_smul,smul_eq_mul,around]
  rw [flip_pair_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [mul_assoc]
  rw [mul_left_comm (tint r)]

theorem earlier (H : Sq κ) (β : ℝ) (i j : Fin N) (hi : i < j) (F G : Channels κ) :
    readings H β i j F G =
      around H β (stampTime i j) (Plaquette.Lattice.strength⁻¹ • shot H F)
        (Plaquette.Lattice.strength⁻¹ • shot H G) / partition H β := by
  rw [readings,around_sums]
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact congrArg (_ * ·) (framed_trace _ _ i j hi false _ _)

theorem later (H : Sq κ) (β : ℝ) (i j : Fin N) (hi : i < j) (F G : Channels κ) :
    readings H β j i G F = readings H β i j F G := by
  rw [earlier H β i j hi F G,readings,around_sums]
  congr 1
  rw [flip_pair_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [mul_comm (tint r)]
  exact congrArg (_ * ·) (framed_trace _ _ i j hi true _ _)


end Surface
end Plaquette
