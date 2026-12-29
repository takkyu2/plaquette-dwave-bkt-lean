module

public import Plaquette.PulseScan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Quantitative overlap of a time-ordered block of two stripes with the low doublet. -/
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


def sumsOver (n : ℕ) (v : ℕ → ℕ → ℝ) := ∑ j ∈ range n, ∑ i ∈ range j, v j i

def factorAt (n : ℕ) := 2*dt n^2 * sumsOver n (fun j i => amplitude (innerGap n j i))

theorem gaps {n j i : ℕ} (hj : j ∈ range n) (hi : i ∈ range j) :
    0 ≤ startGap n j ∧ 0 ≤ innerGap n j i ∧ 0 ≤ endGap n i ∧
    startGap n j + innerGap n j i + endGap n i = 80 := by
  have hh := mem_range.mp hj
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le j) hh
  have h' : (i:ℝ) < j := by exact_mod_cast mem_range.mp hi
  have h'' : (j:ℝ) + 1 ≤ n := by exact_mod_cast hh
  unfold startGap innerGap endGap dt
  refine ⟨mul_nonneg (by linarith) (by positivity),mul_nonneg (by linarith) (by positivity),
    by positivity,?_⟩
  field_simp; ring

theorem total_cost {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    (∑ j ∈ range n, ∑ _i ∈ range j, (2*dt n^2)*c) ≤ c := by
  have h : (∑ j ∈ range n, (j:ℝ))*2 ≤ (n:ℝ)^2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast show (∑ j ∈ range n, j)*2 ≤ n^2 by
      rw [sum_range_id_mul_two,sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simp only [sum_const,card_range,nsmul_eq_mul,← Finset.sum_mul,dt]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hc]

def meshDecay (y : ℝ) (j i : ℕ) := Real.exp (((j:ℝ)-i)*y)

theorem mesh_row (y : ℝ) (j : ℕ) :
    (1-Real.exp y) * (∑ i ∈ range j, meshDecay y j i) =
      Real.exp y * (1-Real.exp y ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ']
    have he (i : ℕ) : meshDecay y (j+1) (i+1) = meshDecay y j i := by
      unfold meshDecay; rw [Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub]
    have hf : meshDecay y (j+1) 0 = Real.exp y ^ (j+1) := by
      rw [meshDecay,Nat.cast_zero,sub_zero,Real.exp_nat_mul]
    simp only [he,hf,mul_add,ih,pow_succ]
    ring

theorem mesh_triangle (y : ℝ) (n : ℕ) :
    (1-Real.exp y)^2 * sumsOver n (meshDecay y) =
      Real.exp y * (n*(1-Real.exp y)-1+Real.exp y^n) := by
  induction n with
  | zero => simp [sumsOver]
  | succ n ih =>
    unfold sumsOver at *
    rw [sum_range_succ,mul_add,ih,sq,mul_assoc,mesh_row,Nat.cast_succ,pow_succ]
    ring

theorem short_exponential : 0.12 ≤ Real.exp (-2.0528) := by
  have hh := Real.exp_bound_div_one_sub_of_interval (x := 0.0528) (by norm_num) (by norm_num)
  have hh' : Real.exp 2.0528 ≤ 25/3 := by
    rw [show (2.0528:ℝ) = 1+1+0.0528 by norm_num,Real.exp_add,Real.exp_add]
    apply le_trans (mul_le_mul (mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_d9.le)
      hh (Real.exp_pos _).le (by norm_num))
    norm_num
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact hh'.trans (by norm_num)


theorem mesh_floor {n : ℕ} (hn : 3000 ≤ n) :
    0.185 ≤ 2*dt n^2 * (0.335 * sumsOver n (meshDecay (-2.0528 * dt n))) := by
  let y := -2.0528 * dt n
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm : (3000:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ dt n := by unfold dt; positivity
  have hw : dt n ≤ 1/3000 := by rw [dt,← one_div]; gcongr
  have hl : 0.999 ≤ Real.exp y := by
    have h := Real.add_one_le_exp y
    unfold y at *; linarith
  have hu : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) hd)
  have he : n*y = -2.0528 := by unfold y dt; field_simp
  have hr : 2.0528*0.999 ≤ n*(1 - Real.exp y) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    have h' := mul_le_mul_of_nonneg_left h hpos.le
    linarith only [h',congrArg (fun x : ℝ => x * Real.exp y) he,hl]
  have hq : 0.12 ≤ Real.exp y ^ n := by rw [← Real.exp_nat_mul,he]; exact short_exponential
  have hb := mul_le_mul hl (show 2.0528*0.999-1+0.12 ≤ n*(1-Real.exp y)-1+Real.exp y^n by
    linarith only [hr,hq]) (by norm_num) (Real.exp_pos _).le
  rw [← mesh_triangle] at hb
  have hs : (1-Real.exp y)^2 ≤ (2.0528 * dt n)^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr hu) _ 2
    have hh := Real.add_one_le_exp y
    unfold y at hh ⊢; linarith only [hh]
  have hz : 0 ≤ sumsOver n (meshDecay y) := by unfold sumsOver meshDecay; positivity
  change 0.185 ≤ 2*dt n^2 * (0.335 * sumsOver n (meshDecay y))
  linarith only [hb.trans (mul_le_mul_of_nonneg_right hs hz)]

theorem factor_floor {n : ℕ} (hn : 3000 ≤ n) : 0.185 ≤ factorAt n := by
  refine le_trans (mesh_floor hn) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold sumsOver
  simp only [Finset.mul_sum]
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  obtain ⟨ha,ht,hb,he⟩ := gaps hj hi
  have hm := amplitude_low ht (by linarith)
  convert hm using 3
  unfold meshDecay innerGap edgeGap
  ring_nf


theorem cont_amplitude : Continuous amplitude := by
  let +nondep : NormedAlgebra ℚ (Op Orb) := .restrictScalars ℚ ℝ _
  have he : Continuous (heat exactH) :=
    exp_continuous.comp (continuous_id.neg.smul continuous_const)
  exact continuous_const.mul (continuous_finsetSum _ (fun _ _ =>
    continuous_finsetSum _ (fun _ _ =>
      continuous_const.dotProduct (he.matrix_mulVec continuous_const))))

theorem factor_exists : ∃ m : ℝ, 0.185 ≤ m ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (factorAt ∘ φ) atTop (𝓝 m) := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (s := Set.Icc (0:ℝ) 80) ⟨0,le_rfl,by norm_num⟩ cont_amplitude.continuousOn
  have hm : 0 ≤ amplitude x := (by positivity : 0 ≤ 0.335 * Real.exp (-x*edgeGap)).trans
    (amplitude_low hx.1 hx.2)
  have he : ∀ᶠ n : ℕ in atTop, factorAt n ∈ Set.Icc 0.185 (amplitude x) := by
    filter_upwards [eventually_ge_atTop 3000] with n hn
    refine ⟨factor_floor hn, le_trans ?_ (total_cost (by omega : 0 < n) hm)⟩
    simp only [factorAt,sumsOver,Finset.mul_sum]
    refine sum_le_sum fun j hj => sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hmax ?_) (by positivity)
    obtain ⟨ha,ht,hb,h⟩ := gaps hj hi
    exact ⟨ht,by linarith⟩
  obtain ⟨m,hm,h⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  exact ⟨m,hm.1,h⟩


end Surface
end Plaquette
