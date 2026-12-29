module

public import Plaquette.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Time reversal of the real pair block, including the one-step offset of the mesh. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Surface Filter Topology

def Reciprocal (F : Channels κ) := ∀ s k, (stripeOp F false s k)ᵀ = stripeOp F true s k

omit [DecidableEq κ] in
theorem pulse_tr {F : Channels κ} (h : Reciprocal F) {T : Sq κ} (ht : Tᵀ = T) :
    (pulse F T)ᵀ = pulse F T := by
  have he (s k : Bool) :
      (bilocal F T false s k)ᵀ = bilocal F T true (!s) (!k) := by
    rw [bilocal,bilocal,transpose_mul,transpose_mul,h,h,ht,
      Bool.not_not,Bool.not_not,Matrix.mul_assoc]
  have ha : (upPart F T false)ᵀ = -upPart F T true :=
    flip_up (bilocal F T false) (bilocal F T true) he
  have hb := congrArg Matrix.transpose ha
  rw [transpose_transpose,transpose_neg] at hb
  rw [pulse,transpose_smul,transpose_sub,ha,hb]
  congr 1
  abel

omit [Fintype κ] [DecidableEq κ] in
theorem triangle_flip (n : ℕ) (B : ℕ → ℕ → Sq κ)
    (h : ∀ j i, j < n → i < j → (B j i)ᵀ = B (n-1-i) (n-1-j)) :
    (∑ j ∈ range n, ∑ i ∈ range j, B j i)ᵀ = ∑ j ∈ range n, ∑ i ∈ range j, B j i := by
  let F (j i : ℕ) := if i < j then B j i else 0
  have he : (∑ j ∈ range n, ∑ i ∈ range j, B j i) =
      ∑ j ∈ range n, ∑ i ∈ range n, F j i := by
    refine sum_congr rfl fun j hj => ?_
    have hv : (range n).filter (fun i => i < j) = range j := by
      have hm := mem_range.mp hj
      ext i; simp [mem_range]; omega
    simp only [F,← sum_filter,hv]
  rw [he]
  simp only [transpose_sum]

  conv_rhs => rw [sum_comm,← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hj' := mem_range.mp hj
  have hi' := mem_range.mp hi
  by_cases hh : i < j
  · simp [F,hh,show n-1-j < n-1-i by omega,h j i hj' hh]
  · simp [F,hh,show ¬n-1-j < n-1-i by omega]

variable {H : Sq κ} {F : Channels κ} (h : H.IsSymm) (hf : Reciprocal F) [Nonempty κ]

include h hf in
theorem pad_sample (n : ℕ) :
    (heat H (dt n*80) * sample H F n)ᵀ = heat H (dt n*80) * sample H F n := by
  rw [sample_eq]
  simp only [Matrix.mul_sum,Matrix.mul_smul,← Matrix.mul_assoc,← heat_add]
  apply triangle_flip
  intro j i hj hi
  have h₁ (k : ℕ) (hk : k < n) : ((n-1-k:ℕ):ℝ) = n-1-(k:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have he (k : ℕ) (hk : k < n) : dt n*80+startGap n (n-1-k) = endGap n k := by
    rw [startGap,endGap,h₁ k hk]; ring
  have hh : endGap n (n-1-j) = dt n*80+startGap n j := by
    rw [startGap,endGap,h₁ j hj]; ring
  have ht : innerGap n (n-1-i) (n-1-j) = innerGap n j i := by
    rw [innerGap,innerGap,h₁ i (by omega),h₁ j hj]; ring
  rw [he i (by omega),hh,ht,transpose_smul,transpose_mul,transpose_mul,
    pulse_tr hf (by rw [heat_tr,h.eq]),heat_tr,heat_tr,h.eq,Matrix.mul_assoc]

include h hf in
theorem shot_tr : (shot H F)ᵀ = shot H F := by
  have h₁ : Tendsto (fun n => dt n * 80) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhds_of_tendsto_nhdsWithin dt_pos).mul_const 80
  have ht := (((continuous_heat H).tendsto 0).comp h₁).mul (sample_limit H F)
  rw [heat_zero,one_mul] at ht
  have he : Continuous (Matrix.transpose : Sq κ → Sq κ) := continuous_id.matrix_transpose
  exact tendsto_nhds_unique ((he.tendsto _).comp ht)
    (ht.congr' (Eventually.of_forall fun n => (pad_sample h hf n).symm))

end Time

end Lattice
end Plaquette
