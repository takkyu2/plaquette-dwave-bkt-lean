module

public import Plaquette.Tails
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positivity of the local representation and the full-electron
conditional gap. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

theorem lift_real (F : Sq α →ₐ[ℝ] Sq κ) (ht : ∀ A, F Aᵀ = (F A)ᵀ)
    {A : Sq α} (ha : A.IsSymm) (hx : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (y : κ → ℝ) :
    0 ≤ y ⬝ᵥ (F A *ᵥ y) := by
  have h : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg (herm ha)
    (fun x => by rw [star_trivial]; exact hx x)
  obtain ⟨m,v,rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp h
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  have he (w : α → ℝ) :
      0 ≤ y ⬝ᵥ (F (vecMulVec w (star w)) *ᵥ y) := by
    let V := vecMulVec (Pi.single a (1:ℝ)) w
    have hv : Vᵀ * V = vecMulVec w (star w) := by
      simp [V,vecMulVec_mul_vecMulVec]
    rw [← hv,map_mul,ht,gram_quad]
    exact quad_self _
  simp only [map_sum,sum_mulVec,dotProduct_sum]
  exact sum_nonneg fun _ _ => he _

theorem Rep.gap (E : Rep κ) (x : κ → ℝ) :
    edgeGap * (x ⬝ᵥ (E.Q *ᵥ x)) ≤ x ⬝ᵥ (E.H *ᵥ x) := by
  have hp (z : Vec) : 0 ≤ z ⬝ᵥ ((exactH - edgeGap • high center) *ᵥ z) := by
    rw [sub_mulVec,smul_mulVec,high,sub_mulVec,one_mulVec,low_act,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,dotProduct_sub,sub_nonneg]
    exact center_gap z
  have ht := lift_real E.atSite E.tr (exactSym.sub ((high_proj center).symm.smul edgeGap)) hp x
  rw [map_sub,map_smul,high,map_sub,map_one,sub_mulVec,smul_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,sub_nonneg] at ht
  exact ht

theorem Rep.nonneg (E : Rep κ) (x : κ → ℝ) : 0 ≤ x ⬝ᵥ (E.H *ᵥ x) :=
  (mul_nonneg (by norm_num [edgeGap]) (E.Q_proj.nonneg x)).trans (E.gap x)

theorem Rep.high_H (E : Rep κ) : E.Q * E.H = E.H := by
  rw [Rep.Q,sub_mul,one_mul,E.PH,sub_zero]

theorem Rep.projected (E : Rep κ) : E.atSite (high center) = E.Q := by
  rw [high,map_sub,map_one]

theorem Rep.drop_sum (E : Rep κ) :
    ∑ i, (E.atSite (drop center i))ᵀ * E.atSite (drop center i) = E.Q := by
  simp only [← E.tr,← map_mul,← map_sum,drop_all,E.projected]

theorem Rep.drop_zero (E : Rep κ) (i : Fock Orb) : E.H * E.atSite (drop center i) = 0 := by
  rw [Rep.H,← map_mul,center_matches.drop_zero,map_zero]

end Lattice
end Plaquette
