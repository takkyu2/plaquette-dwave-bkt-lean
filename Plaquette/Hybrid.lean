module

public import Plaquette.HeatRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The extended thermal operator at strong inverse temperature with arbitrary first- and second-order terms satisfying the physical projection identities. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {E : Type} [Fintype E] [DecidableEq E]
  {Z : E → Sq κ} {g J M : ℝ} {d : ℕ}

variable {B T V L : Sq κ} {I Y : Type} [Fintype I] [Fintype Y]
    {P R : I → Sq κ} {U W : Y → Sq κ}

theorem compare2 (hg : 0 ≤ g) (h : Radius Z d J)
    (hs : 48*J*(d:ℝ)*g ≤ 1) (hh : Ext Z d B M) (ht : Ext Z d T M) (hv : Ext Z d V M)
    (hp : ∀ i, Projection (P i)) (hu : ∀ i, Projection (U i))
    (hr : ∀ i, (1-P i)*R i*(1-P i) = R i) (hw : ∀ i, U i*W i*U i = 0)
    (h₁ : T + lie (∑ i, Z i) B = ∑ i, R i)
    (h₂ : V + lie (∑ i, Z i) (T + (1/2:ℝ) • lie (∑ i, Z i) B) = L + ∑ i, W i)
    {μ : Sq κ →ₗ[ℝ] ℝ} (hl : Law μ)
    (he : g * (expense μ P R + expense μ U W) ≤ μ B) :
    μ (rot (∑ i, Z i) g (-(B + g • T + g^2 • V))) ≤
      g^2 * (‖L‖ + g * (thirdCost d J M + ∑ i, ‖W i‖)) := by
  have ha := absorb (B:=L) hl hg hp hu hr hw he
  have hb := (abs_le.mp ((hl.bound _).trans (extensive hg h hs hh ht hv))).1
  rw [map_sub,approx2,h₁,h₂] at hb
  have hu : μ (rot (∑ i, Z i) g (-(B + g • T + g^2 • V))) =
      -μ (rot (∑ i, Z i) g (B + g • T + g^2 • V)) := by
    simp only [rot,mul_neg,neg_mul,map_neg]
  rw [hu]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (abs_le.mp (hl.bound L)).1 (sq_nonneg g)]

theorem full_thermal (hg : 0 ≤ g) (h : Radius Z d J)
    (hs : 48*J*(d:ℝ)*g ≤ 1) (hh : Ext Z d B M) (ht : Ext Z d T M) (hv : Ext Z d V M)
    (hp : ∀ i, Projection (P i)) (hu : ∀ i, Projection (U i))
    (hr : ∀ i, (1-P i)*R i*(1-P i) = R i) (hw : ∀ i, U i*W i*U i = 0)
    (h₁ : T + lie (∑ i, Z i) B = ∑ i, R i)
    (h₂ : V + lie (∑ i, Z i) (T + (1/2:ℝ) • lie (∑ i, Z i) B) = L + ∑ i, W i)
    (he : ∀ μ, Law μ → g * (expense μ P R + expense μ U W) ≤ μ B)
    {β : ℝ} (hb : 0 ≤ β) :
    ‖exp ((-β) • (B + g • T + g^2 • V))‖ ≤ Real.exp (2*‖∑ i, Z i‖*g +
      (g^2 * (‖L‖ + g * (thirdCost d J M + ∑ i, ‖W i‖))) * β) := by
  rw [neg_smul,← smul_neg]
  exact after_similarity hg hb
    (fun μ hl => compare2 hg h hs hh ht hv hp hu hr hw h₁ h₂ hl (he μ hl))

end Beads
end Plaquette
