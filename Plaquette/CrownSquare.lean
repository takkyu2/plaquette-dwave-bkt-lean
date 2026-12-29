module

public import Plaquette.CrownEngine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A direct completion of the two-group squares. Both orders of the transverse ladder product occur with the same coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

def cas (A Z : Sq κ) := (1/2:ℝ) • (Aᵀ*A + A*Aᵀ) + Z*Z
def square (A : Sq κ) := Aᵀ*A

def penalty (A C Z S : Sq κ) (t q γ : ℝ) :=
    (t/4) • (square (A-C) + square (A-C)ᵀ)
    + ((t+q)/4) • square (Z+S - (2*γ) • (1:Sq κ))
    + ((t-q)/4) • square (Z-S)

theorem identity (ha : Commute A Cᵀ) (hb : Commute Aᵀ C) (hc : Commute Z S)
    (hz : Z.IsSymm) (hs : S.IsSymm) (t q γ : ℝ) :
    (t/2) • (cas A Z + cas C S) - cross A C Z S t q γ = penalty A C Z S t q γ := by
  simp only [cas,cross,penalty,square,transpose_transpose,transpose_add,transpose_sub,
    transpose_smul,transpose_one,hz.eq,hs.eq,add_mul,mul_add,mul_sub,sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,← ha.eq,← hb.eq,← hc.eq]
  module

omit [DecidableEq κ] in
theorem cas_scale (A Z : Sq κ) (x : ℝ) :
    cas (x • A) (x • Z) = x^2 • cas A Z := by
  simp only [cas,transpose_smul,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem cas_wing (b : Bool) (A Z : Sq κ) :
    cas (wing b A) (wing b Z) = wing b (cas A Z) := by
  rw [cas,cas,wing_tr,map_add,map_smul,map_add,map_mul,map_mul,map_mul]

end Crown
end Plaquette
