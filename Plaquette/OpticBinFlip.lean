module

public import Plaquette.OpticBin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Transpose and time reversal of a single integrated field. -/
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

variable [Nonempty κ] {H : Sq κ} (h : H.IsSymm)
include h in
theorem padded (X : Sq κ) (δ : ℝ) (n : ℕ) :
    (heat H (dt n*δ) * scan H Bool.toNat (fun _ => X) δ (dt n) n {false})ᵀ =
      heat H (dt n*δ) * scan H Bool.toNat (fun _ => Xᵀ) δ (dt n) n {false} := by
  simp only [scan_one,Finset.mul_sum,Matrix.mul_smul,← Matrix.mul_assoc,← heat_add,
    transpose_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hl := mem_range.mp hi
  have hk : ((n-1-i:ℕ):ℝ) = n-1-(i:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rw [transpose_smul,transpose_mul,transpose_mul,heat_tr,heat_tr,h.eq,hk,
    show dt n*δ+((n:ℝ)-1-(n-1-i))*(dt n*δ)=((i:ℝ)+1)*(dt n*δ) by ring,
    show ((n:ℝ)-1-i+1)*(dt n*δ) = dt n*δ+(n-1-i)*(dt n*δ) by ring,Matrix.mul_assoc]

include h in
theorem lone_tr (X : Sq κ) (δ : ℝ) : (lone H δ X)ᵀ = lone H δ Xᵀ := by
  have he : Tendsto (fun n => dt n*δ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhds_of_tendsto_nhdsWithin dt_pos).mul_const δ
  have ht := ((continuous_heat H).tendsto 0).comp he
  have hx := ht.mul (lone_limit H X δ)
  have hy := ht.mul (lone_limit H Xᵀ δ)
  rw [heat_zero,one_mul] at hx hy
  have hc : Continuous (Matrix.transpose : Sq κ → Sq κ) := continuous_id.matrix_transpose
  exact tendsto_nhds_unique ((hc.tendsto _).comp hx)
    (hy.congr' (Eventually.of_forall fun n => (padded h X δ n).symm))

end Optic
end Mol
end Plaquette
