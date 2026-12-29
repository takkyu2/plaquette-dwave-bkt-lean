module

public import Plaquette.PrismRates
public import Plaquette.CrownBouquet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exact second moment of a centered axial spin in the trial state of the two groups. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

abbrev Mix := Seven.Prism.Couplings
variable {A X : Sq Bool}

theorem centered_pair (h : Pays A X 0) (d : i ≠ j) :
    (exp (total J A) * (atLeaf i X * atLeaf j X)).trace = 0 := by
  rw [exp_total,atLeaf_eq,atLeaf_eq,weave_mul,weave_mul,weave_trace]
  refine prod_eq_zero (mem_univ i) ?_
  simpa [post,d.symm,Pays] using h

variable (J) [Nonempty J]
theorem centered_square (h : Pays A X 0) (s : Pays A (X*X) x) :
    Pays (total J A) (mean J X * mean J X) (x / pop J) := by
  have e : (exp (total J A) * (total J X * total J X)).trace =
      (exp (total J A) * total J (X*X)).trace := by
    rw [show total J X = ∑ i : J, atLeaf i X from rfl,
      show total J (X*X) = ∑ i : J, atLeaf i (X*X) from rfl,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,
      trace_sum,trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,trace_sum,sum_eq_single_of_mem i (mem_univ i),map_mul]
    intro j _ ne
    exact centered_pair h ne.symm
  have v := s.assemble J
  rw [Pays] at v
  rw [Pays,mean,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,e,v]
  have p := pop_pos J
  field_simp

def deviation (γ : ℝ) := axial - γ • (1:Sq Bool)

theorem centered_axial (h : RingPoint t w r γ) : Pays (singleField t r γ) (deviation γ) 0 := by
  have z := h.axial_one.sub ((pays_one _).scale γ)
  simpa [deviation] using z

theorem axial_square : axial * axial = (1/4:ℝ) • (1:Sq Bool) := by
  ext i j
  cases i <;> cases j <;> norm_num [axial,poleBit,Matrix.mul_apply,Fintype.sum_bool]

theorem centered_size (h : RingPoint t w r γ) :
    Pays (singleField t r γ) (deviation γ * deviation γ) (1/4-γ^2) := by
  rw [deviation,sub_mul,mul_sub,mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,one_mul,mul_one,axial_square]
  have z := ((pays_one (singleField t r γ)).scale (1/4)).sub (h.axial_one.scale γ)
  have q := z.sub ((h.axial_one.scale γ).sub (((pays_one _).scale γ).scale γ))
  convert q using 1; ring

theorem diff_cost (h : RingPoint t w r γ) :
    Gibbs.avg (trial J t r γ) (square (axDiff J)) = 2*((1/4-γ^2)/pop J) := by
  have a := (centered_axial h).mean J
  have b := centered_square J (centered_axial h) (centered_size h)
  let X := mean J (deviation γ)
  let U := wing false X
  let V := wing true X
  have z : axDiff J = U - V := by
    have e : X = mean J axial - γ • (1:Block J) := by
      rw [show X = mean J (axial - γ • (1:Sq Bool)) from rfl,mean,total_sub,total_smul,
        smul_sub,smul_comm]
      rw [show (pop J)⁻¹ • total J 1 = (1:Block J) from mean_one]
      rfl
    dsimp only [U,V]
    rw [e,map_sub,map_sub,map_smul,map_smul,map_one,map_one,sub_sub_sub_cancel_right]
    rfl
  have d : (axDiff J)ᵀ = axDiff J := by rw [axDiff,transpose_sub,group_tr,group_tr,axial_tr]
  have q := (((b.wing false).sub (a.pair a)).sub ((a.pair a).sub (b.wing true))).gibbs
    (trial_sym J t r γ)
  simp only [map_mul,zero_mul,sub_zero,zero_sub,sub_neg_eq_add,←two_mul] at q
  rw [square,d,z,sub_mul,mul_sub,mul_sub,← (wing_comm X X).eq]
  exact q

end Twins
end Crown
end Plaquette
