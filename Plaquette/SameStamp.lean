module

public import Plaquette.DoublePrint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Uniform trace bound for coincident windows. -/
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


def calibrated (F : Channels κ) := ∀ q k b, BoundedTag (stripePair F q k b)

theorem collision {H : Sq κ} (h : H.IsSymm) (i : Fin N) {β : ℝ} (hb : 80*N ≤ β)
    (A B : Bool → Sq κ) (ha : ∀ b, BoundedTag (A b)) (hc : ∀ b, BoundedTag (B b)) :
    |quartet (Surface.thermal H β) (reel N) (tagged i A) (tagged i B) / partition H β| ≤
      Real.exp 8 := by
  obtain ⟨u,v,he⟩ := around_one i
  have hn := reel_nodup N
  have ht : duration β (reel N) = β := time_span β N
  rw [he,duration_join,duration_mark] at ht
  rw [he] at hn
  obtain ⟨hu,hv⟩ := left_out hn
  let F := four (tagged i A) (tagged i B)
  have hf : ∀ j, BoundedTag (F j (some i)) := by
    intro j
    fin_cases j <;> simp [F,four,tagged,ha,hc]
  have hm := four_bound H (by norm_num : (0:ℝ) ≤ 80) _ hf univ
  have hh := (Estimate.free H (duration_nonneg hb u)).times
    (hm.times (Estimate.free H (duration_nonneg hb v)))
  rw [ht,mul_one,one_mul] at hh
  have idle := idle_frame false i i A B
  simp only [frame,Bool.false_eq_true,ite_false] at idle
  rw [quartet,he,jets_before _ _ _ _ _ (idle u hu hu),jets_one _ _ _ _ _ (idle v hv hv),
    blank_general,blank_general]
  exact hh.trace_ratio h

theorem sum_pair_le {f : Bool → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ 2*a := by
  rw [Fintype.sum_bool,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h _) (h _))

theorem same_block {H : Sq κ} (h : H.IsSymm) (i : Fin N) {β : ℝ} (hb : 80*N ≤ β)
    {F G : Channels κ} (hf : calibrated F) (hg : calibrated G) :
    |readings H β i i F G| ≤ 110000 := by
  have he : Real.exp 8 ≤ 6561 := by
    rw [show (8:ℝ) = (8:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 8) (by norm_num)
  rw [readings]
  simp only [Finset.sum_div]
  refine le_trans ?_ (show (2:ℝ)*(2*(2*(2*6561))) ≤ 110000 by norm_num)
  refine sum_pair_le fun q => sum_pair_le fun k => sum_pair_le fun r => sum_pair_le fun s => ?_
  rw [mul_div_assoc,abs_mul,abs_mul]
  have ht := mul_le_mul (tint_le q) (tint_le r) (abs_nonneg _) zero_le_one
  rw [one_mul] at ht
  exact (mul_le_mul ht ((collision h i hb _ _ (hf q k) (hg r s)).trans he)
    (abs_nonneg _) zero_le_one).trans (by norm_num)


end Surface
end Plaquette
