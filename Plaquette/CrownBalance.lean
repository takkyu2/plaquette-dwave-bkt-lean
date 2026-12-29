module

public import Plaquette.CrownSquare
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Subtract the original exponent from the two single-group comparison exponents. -/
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

variable (J)

def modelLength (b : Bool) := wing b ((pop J^2)⁻¹ • lengthSq J)
def away (b : Bool) (w : ℝ) := modelLength J b - (w^2) • (1:Double J)
def extra (t q γ : ℝ) :=
    penalty (group J false up) (group J true up) (group J false axial) (group J true axial) t q γ
def roof (t w : ℝ) := twin (zone (pop J) t w (lengthSq J))
def losses (t q w γ : ℝ) :=
    extra J t q γ + (1/4:ℝ) • (square (away J false w) + square (away J true w))

theorem cas_eq : cas (high J) (height J) = lengthSq J := by
  have he : lengthSq J = (1/2:ℝ) • (lengthSq J + lengthSq J) := by module
  rw [cas,high_tr,he]
  nth_rw 1 [length_alt]
  rw [lengthSq]
  module

theorem length_correct (b : Bool) :
    cas (group J b up) (group J b axial) = modelLength J b := by
  rw [group,group,cas_wing,mean,mean,cas_scale,inv_pow]
  change wing b ((pop J^2)⁻¹ • cas (high J) (height J)) = _
  rw [cas_eq];rfl

theorem weight_tr (b : Bool) : (modelLength J b)ᵀ = modelLength J b := by
  rw [modelLength,wing_tr,transpose_smul,length_tr]

theorem away_tr (b : Bool) (w : ℝ) : (away J b w)ᵀ = away J b w := by
  rw [away,transpose_sub,weight_tr,transpose_smul,transpose_one]

theorem zone_sym (t w : ℝ) : (zone (pop J) t w (lengthSq J)).IsSymm := by
  simp only [IsSymm,zone,transpose_add,transpose_smul,length_tr,defect,sq,
    transpose_mul,transpose_sub,transpose_one]

theorem roof_sym (t w : ℝ) : (roof J t w).IsSymm := twin_sym (zone_sym ..)

theorem zone_group [Nonempty J] (b : Bool) (t w : ℝ) :
    wing b (zone (pop J) t w (lengthSq J)) =
      pop J • ((t/2) • modelLength J b + (1/4:ℝ) • square (away J b w)) := by
  have hp := pop_pos J
  have he : wing b (defect (pop J) w (lengthSq J)) = away J b w := by
    rw [away,defect,map_sub,map_smul _ (w^2),map_one]; rfl
  rw [zone,map_add,map_smul,map_smul,map_pow,he,smul_add,square,away_tr,sq,smul_smul,
    smul_smul,modelLength,map_smul,smul_smul,
    show pop J * (1/4:ℝ) = pop J/4 by ring,
    show pop J*(t/2)*(pop J^2)⁻¹ = t/(2*pop J) by field_simp]

theorem transverse (t q γ : ℝ) :
    (t/2) • (modelLength J false + modelLength J true) -
      cross (group J false up) (group J true up) (group J false axial) (group J true axial)
        t q γ = extra J t q γ := by
  rw [← length_correct J false,← length_correct J true]
  refine identity ?_ ?_ ?_ ?_ ?_ t q γ
  · rw [group_tr]; exact wing_comm ..
  · rw [group_tr]; exact wing_comm ..
  · exact wing_comm ..
  · rw [IsSymm,group_tr,axial_tr]
  · rw [IsSymm,group_tr,axial_tr]

theorem balance [Nonempty J] (t q w γ : ℝ) :
    roof J t w - engine J t q γ = pop J • losses J t q w γ := by
  rw [roof,twin,zone_group,zone_group,engine,losses,← transverse]
  module

end Crown
end Plaquette
