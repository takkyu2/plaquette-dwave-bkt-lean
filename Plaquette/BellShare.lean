module

public import Plaquette.Bell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Monogamy for projections which vanish outside the true two-doublet sector. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {L R F : Rep κ}


theorem bell_commute (h₁ : Apart L F) (h₂ : Apart R F) (A : Op Orb) :
    Commute (bell L R) (F.atSite A) := by
  have hh (a b : Bool) : Commute (bUnit L R a b) (F.atSite A) :=
    (h₁.left (unit_even a b) _).mul_left (h₂.left (unit_even a b) _)
  exact (((hh _ _).add_left (hh _ _)).sub_left (hh _ _)).sub_left (hh _ _)

theorem bell_middle (h : Apart L R) (h₁ : Apart L F) (h₂ : Apart R F) (a b : Bool) :
    bell L R * bUnit L F a b * bell L R =
      if a = b then bell L R * F.atSite (unit a b) else 0 := by
  change bell L R * (L.atSite (unit a b) * F.atSite (unit a b)) * bell L R = _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (F.atSite _),(bell_commute h₁ h₂ _).symm.eq,
    ← Matrix.mul_assoc,bell_center h]
  split <;> simp

theorem bell_triple (h : Apart L R) (h₁ : Apart L F) (h₂ : Apart R F) :
    bell L R * bell L F * bell L R = bell L R * F.P := by
  conv_lhs => lhs; rhs; unfold bell
  simp only [mul_sub,mul_add,sub_mul,add_mul,bell_middle h h₁ h₂]
  simp [Rep.P,both_atoms,mul_add,add_comm]

variable {μ : Sq κ →ₗ[ℝ] ℝ} (hk : Law μ)
include hk

theorem bell_drop (h : Apart L R) (h₁ : Apart L F) (h₂ : Apart R F) :
    μ (bell L R * bell L F * bell L R) ≤ μ (bell L R) := by
  have hh := hk.square (F.Q * bell L R)
  have hc : Commute (bell L R) F.Q :=
    (Commute.one_right _).sub_right (bell_commute h₁ h₂ sieve)
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (F.Qᵀ),F.Q_proj.square,
    bell_tr h,← hc.eq,← Matrix.mul_assoc,bell_sq h,Matrix.smul_mul,map_smul,
    smul_eq_mul,Rep.Q,mul_sub,mul_one,map_sub] at hh
  rw [bell_triple h h₁ h₂]
  linarith only [hh]

theorem splitting {A B : Sq κ} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hs : B*B = (2:ℝ) • B) (hc : μ (A*B*A) ≤ μ A) :
    2 * μ (A*B) ≤ μ A + μ B := by
  have hu := hk.square (B*A-B)
  have he := hk.swap A B
  rw [ha,hb] at he
  rw [transpose_sub,transpose_mul,hb,ha,sub_mul,mul_sub,mul_sub,
    ← Matrix.mul_assoc,Matrix.mul_assoc A,
    ← Matrix.mul_assoc B B,hs,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul] at hu
  simp only [map_sub,map_smul,smul_eq_mul,← he] at hu
  linarith only [hu,hc]

theorem bell_share (h : Apart L R) (h₁ : Apart L F) (h₂ : Apart R F) :
    2 * μ (bell L R * bell L F) ≤ μ (bell L R) + μ (bell L F) :=
  splitting hk (bell_tr h) (bell_tr h₁) (bell_sq h₁) (bell_drop hk h h₁ h₂)

end Lattice
end Plaquette
