module

public import Plaquette.CrownBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Group means of unit contractions and their basic estimates. -/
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

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

def Simple (Y : Double J) := ∃ (b : Bool) (A : Sq Bool), ‖A‖ ≤ 1 ∧ Y = group J b A

variable {Y Z : Double J} [Nonempty J]

theorem Simple.norm (hy : Simple Y) : ‖Y‖ ≤ 1 := by
  obtain ⟨b,A,ha,rfl⟩ := hy
  exact (norm_group ..).trans ha

omit [Nonempty J] in
theorem Simple.tr (hy : Simple Y) : Simple Yᵀ := by
  obtain ⟨b,A,ha,rfl⟩ := hy
  exact ⟨b,Aᵀ,by rw [norm_tr];exact ha,group_tr ..⟩

theorem Simple.comm (hy : Simple Y) (hz : Simple Z) :
    ‖lie Y Z‖ ≤ 2 / pop J := by
  obtain ⟨b,A,ha,rfl⟩ := hy
  obtain ⟨d,B,hb,rfl⟩ := hz
  rw [undo_spin J,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos J)),
    inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (pop_pos J).le
  refine (norm_comm ..).trans ?_
  nlinarith [norm_nonneg A,norm_nonneg B]

theorem mean_one : mean J 1 = 1 := by
  simp only [mean,total,map_one,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  change (pop J)⁻¹ • (pop J • (1:Block J)) = _
  rw [smul_smul,inv_mul_cancel₀ (pop_pos J).ne',one_smul]

theorem simple_one : Simple (1:Double J) :=
  ⟨false,1,by simp,by rw [group,mean_one,map_one]⟩

theorem simple_up (J : Type) [Fintype J] [DecidableEq J] (b : Bool) :
    Simple (group J b up) := ⟨b,up,norm_up,rfl⟩

theorem simple_down (J : Type) [Fintype J] [DecidableEq J] (b : Bool) :
    Simple (group J b down) := ⟨b,down,norm_down,rfl⟩

theorem simple_axis (J : Type) [Fintype J] [DecidableEq J] (b : Bool) :
    Simple (group J b axial) := ⟨b,axial,norm_axial,rfl⟩

omit [Nonempty J] in
theorem group_scale (b : Bool) (A : Sq Bool) (x : ℝ) :
    group J b (x • A) = x • group J b A := by
  rw [group,mean,total_smul,smul_comm,map_smul]
  rfl

end Crown
end Plaquette
