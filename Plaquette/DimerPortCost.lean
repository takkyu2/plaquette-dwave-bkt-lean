module

public import Plaquette.DimerPort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Row and column sums of the physical hopping, and its deviation from the active-orbital hopping. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


theorem basic_row (i : Index n d) (a : Orb) (q : Bool) : Bound ((raw i).atSite (act1 q a)) 1 := by
  rw [raw_act]
  cases q
  · exact create_bound order _
  exact (create_bound order _).transpose

theorem arm_row (i : Index n d) (a : Channel) (q : Bool) :
    Bound (port i (.inl a) q) 2 := by
  rw [port,source,arm_eq,map_sub,sub_eq_add_neg]
  exact ((basic_row ..).add (basic_row ..).neg).mono (by norm_num)

theorem crossing_row {k : Port} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : Index n d, ∀ q, Bound (port i k q) c) (i j : Index n d) :
    Bound (crossing i j k) (2*c^2) := by
  rw [crossing,sub_eq_add_neg]
  exact (((h i true).mul (h j false) hc hc).add ((h i false).mul (h j true) hc hc).neg).mono
    (by linarith)

theorem beam_row (i j : Index n d) : Bound (beam (seat i) (seat j)) 16 := by
  rw [beam_eq]
  apply (Bound.sum_const (fun k : Channel =>
    (crossing_row (by norm_num : (0:ℝ) ≤ 2) (fun u q => arm_row u k q) i j).smul (1/2))).mono
  norm_num [Channel]

theorem bulk_row (i j : Index n d) : Bound (bulk i j) 28 := by
  apply (Bound.sum_const (fun a : Orb =>
    crossing_row (k:=.inr a) zero_le_one (fun u q => basic_row u a q) i j)).mono
  norm_num [Orb]

theorem tunnel_row (i j : Index n d) {ξ : ℝ} (hx : 0 ≤ ξ) (hy : ξ ≤ 1) :
    Bound (tunnel i j ξ) 28 := by
  rw [tunnel_eq]
  apply (((beam_row i j).smul (1-ξ)).add ((bulk_row i j).smul ξ)).mono
  rw [abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr hy)]
  linarith

theorem bulk_norm (i j : Index n d) : ‖bulk i j‖ ≤ 28 := by
  have hh (a : Orb) : ‖crossing i j (.inr a)‖ ≤ 2 :=
    (minus_cap (product_le (short_creation (raw i) true a) (short_creation (raw j) false a))
      (product_le (short_creation (raw i) false a) (short_creation (raw j) true a))).trans
      (by norm_num)
  exact (sum_norm hh).trans (by norm_num [Orb])

theorem tunnel_diff (i j : Index n d) {ξ : ℝ} (hx : 0 ≤ ξ) :
    ‖tunnel i j ξ - beam (seat i) (seat j)‖ ≤ 44*ξ := by
  rw [tunnel_eq,show (1-ξ) • beam (seat i) (seat j) + ξ • bulk i j - beam (seat i) (seat j) =
    ξ • (bulk i j - beam (seat i) (seat j)) by module,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((minus_cap (bulk_norm i j) (short_beam ..)).trans
    (by norm_num)) hx

end Dimer
end Mol
end Plaquette
