module

public import Plaquette.CrownBlend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The total spin square commutes with every group mean. -/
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

variable (J)
theorem total_center (A : Sq Bool) : Commute (total J A) (lengthSq J) := by
  have ha := length_comm J
  have hb : Commute (high J) (lengthSq J) := by
    have hh := congrArg Matrix.transpose ha.eq
    rw [transpose_mul,transpose_mul,low_tr,length_tr] at hh
    exact hh.symm
  have he : A = A true false • up + A false true • down +
      (A true true - A false false) • axial + ((A true true + A false false)/2) • (1:Sq Bool) := by
    ext i j
    cases i <;> cases j <;>
      simp [up,down,axial,poleBit] <;> ring
  have ht (U V : Sq Bool) : total J (U+V) = total J U + total J V := by
    simp [total,sum_add_distrib]
  have hc : Commute (height J) (lengthSq J) := by
    have hu := ((hb.mul_left ha).sub_left (ha.mul_left hb)).smul_left (1/2:ℝ)
    rw [high_low,smul_smul,show (1:ℝ)/2*2=1 by norm_num,one_smul] at hu
    exact hu
  rw [he,ht,ht,ht,total_smul,total_smul,total_smul,total_smul]
  refine (((hb.smul_left _).add_left (ha.smul_left _)).add_left (hc.smul_left _)).add_left ?_
  simp only [total,map_one,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact ((Commute.one_left _).smul_left _).smul_left _

theorem group_center (c d : Bool) (A : Sq Bool) :
    Commute (group J c A) (modelLength J d) := by
  by_cases h : c=d
  · subst d
    exact (((total_center J A).smul_left _).smul_right _).map (wing c)
  cases c <;> cases d
  · exact (h rfl).elim
  · exact wing_comm ..
  · exact (wing_comm ..).symm
  exact (h rfl).elim

variable {J} {U : Double J}
theorem Simple.central (h : Simple U) (d : Bool) : Commute U (modelLength J d) := by
  obtain ⟨b,A,_,rfl⟩ := h
  exact group_center J b d A

theorem Simple.swap (h : Simple U) (t q γ : ℝ) :
    lie (engine J t q γ) U = spinLie (pop J) U (extra J t q γ) := by
  rw [← transverse,spinLie,lie_sub,lie_smul,lie_add,lie_eq_zero (h.central false),
    lie_eq_zero (h.central true),add_zero,smul_zero,zero_sub,← lie_flip,engine,lie_scale]

end Crown
end Plaquette
