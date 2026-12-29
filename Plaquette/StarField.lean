module

public import Plaquette.StarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absorb the full longitudinal field of each cell after adding all its outgoing and incoming edges. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ)
include h

omit [DecidableEq I] [Fintype E] in
theorem field_bound {u : ℝ} (hu : |u| ≤ 6) {A : Sq κ} (ha : Aᵀ = A) :
    -(zz/2)*μ (A*A) - (63*ff + u*pole)*μ A ≤ 1312 := by
  have ht := h.cauchy_sq 1 A
  rw [transpose_one,one_mul,one_mul,h.one,ha,one_mul] at ht
  have hp : 0 ≤ μ (A*A) := (sq_nonneg _).trans ht
  have hh : |63*ff + u*pole| ≤ 416 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 63)]
    linarith only [ff_range,mul_le_mul hu pole_cap (abs_nonneg _) (by norm_num)]
  have hf := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hf
  linarith only [mul_le_mul_of_nonneg_right zz_range.1.le hp,hf,ht,
    sq_nonneg (66*μ A + (63*ff + u*pole))]

open Crystal

theorem bundle_field {u : ℝ} (hu : |u| ≤ 6) (b : Fin 64 → I) :
    (∑ k : Pair 64, G.potential μ (b k.val.1) (b k.val.2)) -
        u*pole * (∑ i, μ (G.up (b i))) ≤
      4096*jj*μ (G.spinMean b * G.spinMean b) + 1312 := by
  have he := twice_sum (fun i j => G.potential μ (b i) (b j))
    (fun _ _ => G.potential_symm h _ _)
  rw [G.potential_sum] at he
  have hd := sum_nonneg (s := univ) (fun i _ => G.potential_diag h (b i))
  rw [sum_add_distrib,← Finset.mul_sum,← map_sum] at hd
  have hs : (∑ i, G.up (b i))ᵀ = ∑ i, G.up (b i) := by simp only [up,transpose_sum,Rep.z_tr]
  rw [← map_sum]
  linarith only [he,hd,field_bound h hu hs]

end Net
end Lattice
end Plaquette
