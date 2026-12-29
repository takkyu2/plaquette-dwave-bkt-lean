module

public import Plaquette.OpticBin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Uniform replacement of a time-averaged one-label coefficient by an insertion at the left edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time Filter Topology NormedSpace
open Surface (block scan scan_one scan_limit)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℝ}

variable [Nonempty κ] {H X : Sq κ} {a : ℝ}

theorem Slip.scan_at (h : Slip H X δ a) (hp : 0 ≤ δ) {n : ℕ} (hn : 0 < n) :
    Estimate H δ a (scan H Bool.toNat (fun _ => X) δ (dt n) n {false} - X * heat H δ) := by
  have hr : 0 ≤ dt n := by unfold dt;positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : (n:ℝ) * dt n = 1 := mul_inv_cancel₀ hn'.ne'
  let L (i : ℕ) := ((n:ℝ)-1-i)*(dt n*δ)
  let R (i : ℕ) := ((i:ℝ)+1)*(dt n*δ)
  have he (i : ℕ) (hi : i ∈ range n) :
      Estimate H δ (|dt n| * a) (dt n •
        (heat H (L i) * X * heat H (R i) - X * heat H δ)) := by
    refine (h.inside ?_ ?_ ?_).smul _
    · have ht : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
      exact mul_nonneg (by linarith only [ht]) (by positivity)
    · unfold R;positivity
    unfold L R;rw [← add_mul,show (n:ℝ)-1-i+(i+1) = n by ring,← mul_assoc,hm,one_mul]
  have hh := Estimate.many he
  rw [sum_const,card_range,nsmul_eq_mul,abs_of_nonneg hr,← mul_assoc,hm,one_mul] at hh
  simp only [smul_sub,sum_sub_distrib,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,hm,one_smul] at hh
  rw [scan_one];exact hh

theorem Slip.cost (h : Slip H X δ a) (hp : 0 ≤ δ) :
    Estimate H δ a (lone H δ X - X * heat H δ) := by
  refine Estimate.closed (c:=fun _ => a) ?_ tendsto_const_nhds
    ((lone_limit H X δ).sub_const (X * heat H δ))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using h.scan_at hp hn

end Optic
end Mol
end Plaquette
