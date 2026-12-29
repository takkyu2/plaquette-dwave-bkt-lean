module

public import Plaquette.Fringe
public import Plaquette.MeanPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Energy sum rule on a bounded-band matrix of double commutators. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable [Nonempty κ] {H A B : Sq κ} {β r : ℝ}

omit [Nonempty κ] in
theorem mixed_ward (H A B : Sq κ) (β : ℝ) :
    state H β (lie A (lie H B)) = state H β (lie B (lie H A)) := by
  have he : state H β (lie H (lie A B)) = 0 :=
    ward ((Commute.refl H).smul_left (-β)) _
  rw [lie_deriv,lie_flip (lie H A),map_add,map_neg] at he
  linarith only [he]

theorem mixed_sum_rule (h : H.IsSymm) (hb : 0 < β) (ha : Aᵀ = A) (hc : Bᵀ = B)
    (h₁ : state H β (double H A) ≤ r) (h₂ : state H β (double H B) ≤ r) :
    state H β (lie A (lie H B)) ≤ r := by
  have hp := positive_double h hb (show (A-B)ᵀ = A-B by rw [transpose_sub,ha,hc])
  rw [double,lie_sub H,lie_diff,lie_sub,lie_sub,map_sub,map_sub,map_sub,
    mixed_ward H B A] at hp
  unfold double at h₁ h₂
  linarith only [h₁,h₂,hp]

variable {X : Type} [Fintype X] [Nonempty X]

theorem mean_band (h : H.IsSymm) (hb : 0 < β) (V : X → Sq κ)
    (ha : ∀ i, (V i)ᵀ = V i) (hr : 0 ≤ r)
    (he : ∀ i, state H β (double H (V i)) ≤ r) (s : X → Finset X)
    (hs : ∀ i, (s i).card ≤ 343)
    (hd : ∀ i j, j ∉ s i → lie (V j) (lie H (V i)) = 0) :
    state H β (double H ((Fintype.card X : ℝ)⁻¹ • ∑ i, V i)) ≤
      343 * r / (Fintype.card X:ℝ) := by
  have hc (i : X) : (∑ j, state H β (lie (V j) (lie H (V i)))) ≤ 343 * r := by
    rw [← sum_subset (s₁ := s i) (subset_univ _) (fun j _ hj => by rw [hd i j hj,map_zero])]
    refine (sum_le_sum fun j _ => mixed_sum_rule h hb (ha j) (ha i) (he j) (he i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) hr
  rw [double,lie_scale,lie_smul,lie_smul,lie_last,lie_last]
  simp only [lie_first,map_smul,map_sum,smul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => hc i) (by positivity)) (by positivity)) ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hX : 0 < (Fintype.card X:ℝ) := by positivity
  exact le_of_eq (by field_simp)


end Time

end Lattice
end Plaquette
