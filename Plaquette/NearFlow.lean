module

public import Plaquette.FlowScale
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The forced comparison near the two sources keeps the full geometric rate. A logarithmic correction is controlled before converting back to a positive ratio. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Plaquette
namespace Scale


variable {C E V e v : ℝ} {i : ℕ}

theorem response_scale (hC : 0 ≤ C) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (h₁ : 8*(C+1)*E ≤ V) (h₂ : 32*C*V ≤ 1)
    (he : 0 ≤ e) (hv : 0 ≤ v) (he' : e ≤ width E i) (hv' : v ≤ width V i) :
    v/4 + C*e + C*(v+e)^2 ≤ width V (i+1) := by
  have h₃ : E ≤ V := by nlinarith
  have hh : C*(V+E)^2 ≤ V/8 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : V+E ≤ 2*V) 2) hC).trans ?_
    linarith [mul_le_mul_of_nonneg_right h₂ hV]
  let a := (1/2:ℝ)^i
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw : v+e ≤ (V+E)*a := by rw [add_mul]; exact add_le_add hv' he'
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hC
  rw [mul_pow,← mul_assoc] at hs
  have hk := hs.trans (mul_le_mul hh (by nlinarith : a^2 ≤ a) (sq_nonneg _) (by positivity))
  have hl := mul_le_mul_of_nonneg_left he' hC
  rw [width,← mul_assoc] at hl
  have hl' : C*e ≤ V/8*a := hl.trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  rw [width_succ]
  change v ≤ V*a at hv'
  change _ ≤ V*a/2
  linarith

theorem compare_scales (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h₁ : 8*(C+1)*E ≤ V) (h₂ : 32*C*V ≤ 1)
    {e v : ℕ → ℝ} {N : ℕ} (hi : v 0 ≤ V)
    (he : ∀ i ≤ N, 0 ≤ e i ∧ e i ≤ width E i)
    (hv : ∀ i ≤ N, 0 ≤ v i)
    (hs : ∀ i < N, v i ≤ width V i →
      v (i+1) ≤ v i/4 + C*e i + C*(v i+e i)^2) :
    ∀ i ≤ N, v i ≤ width V i := by
  have hV := (hv 0 (Nat.zero_le _)).trans hi
  intro i
  induction i with
  | zero => intro _; simpa [width] using hi
  | succ i ih =>
    intro h
    have h' := Nat.le_of_succ_le h
    exact (hs i h (ih h')).trans (response_scale hC hE hV h₁ h₂
      (he i h').1 (hv i h') (he i h').2 (ih h'))

theorem cost_sum (hE : 0 ≤ E) (s : Finset ℕ) :
    ∑ i ∈ s, width E i ≤ 2*E := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left E
  have ht : HasSum (width E) (2*E) := by
    rw [show 2*E = E*(1-1/2:ℝ)⁻¹ by ring]
    exact hh
  exact sum_le_hasSum s (fun _ _ => by unfold width; positivity) ht

theorem log_total {N : ℕ} {v e a : ℕ → ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (he : ∀ i < N, e i ≤ width E i) (hv : ∀ i < N, v i ≤ width V i)
    (ha : ∀ i < N, |a i| ≤ C*(v i+e i)) :
    |∑ i ∈ Finset.range N, a i| ≤ 2*C*(V+E) := by
  have h := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.range N) fun i hi =>
      (ha i (Finset.mem_range.mp hi)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (hv i (Finset.mem_range.mp hi)) (he i (Finset.mem_range.mp hi))) hC))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (cost_sum hV _) (cost_sum hE _)) hC).trans_eq ?_)
  ring

end Scale
end Plaquette
