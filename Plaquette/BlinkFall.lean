module

public import Plaquette.BlinkWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Counting the admissible slices for a simultaneous four-field insertion. -/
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

namespace Blink
open Time Filter Topology Surface
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable {H : Sq κ} {F : Fin 4 → Sq κ} {δ a r : ℝ}

def count (r : ℝ) (n k : ℕ) := ∏ j ∈ range k, ((n:ℝ)*r-j*r)

theorem count_start (k : ℕ) : count r 0 k = if k = 0 then 1 else 0 := by
  split
  · next h => simp [count,h]
  · next h => exact prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero h)) (by simp)

theorem count_step (r : ℝ) (n k : ℕ) :
    count r (n+1) k = count r n k + r*k*count r n (k-1) := by
  cases k with
  | zero => simp [count]
  | succ k =>
    rw [Nat.succ_sub_one,count,prod_range_succ',count,prod_range_succ]
    simp only [Nat.cast_succ,Nat.cast_zero,zero_mul,sub_zero,add_mul,add_sub_add_right_eq_sub]
    unfold count
    ring

theorem count_limit (k : ℕ) : Tendsto (fun n => count (dt n) n k) atTop (𝓝 1) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)*dt n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)).symm
  have hdt : Tendsto dt atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht (j : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)*dt n-j*dt n) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using he.sub (hdt.const_mul (j:ℝ))
  simpa only [count,prod_const_one] using tendsto_finsetProd (range k) (fun j _ => ht j)

theorem ideal (h : Skew F) (H : Sq κ) (r : ℝ) (n : ℕ) (s : Fock (Fin 4)) :
    scan H Fin.val F 0 r n s = count r n s.card • product F s := by
  induction n generalizing s with
  | zero =>
    simp only [scan_start,count_start,card_eq_zero]
    split
    · next h => subst s; simp [product]
    · simp
  | succ n ih =>
    have he (i : Fin 4) (hi : i ∈ s) :
        signAt Fin.val i s • (F i * (heat H (r*0) * scan H Fin.val F 0 r n (s.erase i))) =
          count r n (s.card-1) • product F s := by
      rw [mul_zero,heat_zero,one_mul,ih,card_erase_of_mem hi,Matrix.mul_smul,smul_comm,pick h s i hi]
    rw [scan_cons,sum_congr rfl he,sum_const,← Nat.cast_smul_eq_nsmul ℝ,
      mul_zero,heat_zero,one_mul,ih,count_step]
    module

theorem equal_time (h : Skew F) :
    Surface.block 0 Fin.val F univ = F 0 * (F 1 * (F 2 * F 3)) := by
  have hz := scan_limit (0:Sq κ) Fin.val F 0 univ
  rw [neg_zero,zero_smul] at hz
  rw [← full h]
  apply tendsto_nhds_unique hz
  have hc := (count_limit (univ : Fock (Fin 4)).card).smul_const (product F univ)
  rw [one_smul] at hc
  exact hc.congr' (Eventually.of_forall fun n => (ideal h _ _ _ _).symm)

end Blink

end Optic
end Mol
end Plaquette
