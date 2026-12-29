module

public import Plaquette.SevenClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Gap estimate on the full orthogonal complement, and an explicit order parameter. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

variable {A : Op Orb} {x y v w : Vec} {E : ℝ}

theorem transition_bound (v : Ground A y 8 E)
    (a : Near Trial.six x E) (b : Near Trial.eight y E) :
    0.24161 < y ⬝ᵥ (pairD *ᵥ x) ∧ y ⬝ᵥ (pairD *ᵥ x) < 0.24164 := by
  have d : Bound pairD 1 := D_bound _ _
  have c : Trial.six ⬝ᵥ Trial.six ≤ 2 := by
    rw [Trial.six,place_norm,Trial.square3];norm_num
  have k := (cs (Trial.eight - y) (pairD *ᵥ Trial.six)).trans
    (mul_le_mul b.close ((act_size d zero_le_one Trial.six).trans
      (mul_le_mul_of_nonneg_left c (by norm_num))) (quad_self _) (by norm_num))
  have j := (cs y (pairD *ᵥ (Trial.six - x))).trans
    (mul_le_mul_of_nonneg_left ((act_size d zero_le_one (Trial.six-x)).trans
      (mul_le_mul_of_nonneg_left a.close (by norm_num))) (quad_self _))
  rw [sub_dotProduct] at k
  rw [mulVec_sub,dotProduct_sub,v.unit] at j
  have h₁ : |Trial.eight ⬝ᵥ (pairD *ᵥ Trial.six) - y ⬝ᵥ (pairD *ᵥ Trial.six)| ≤ 1/10^6 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [k]
  have h₂ : |y ⬝ᵥ (pairD *ᵥ Trial.six) - y ⬝ᵥ (pairD *ᵥ x)| ≤ 1/10^6 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [j]
  constructor <;> linarith only [Trial.transition.1,Trial.transition.2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem Couple.gap (p : Couple A x y E) (z : Vec) (u : x ⬝ᵥ z = 0)
    (v : y ⬝ᵥ z = 0) : (E + 0.0116)*(z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) := by
  exact (mul_le_mul_of_nonneg_right
    (show E + 0.0116 ≤ bottom by unfold bottom; linarith only [p.six.upper])
    (quad_self _)).trans (p.above z u v)

theorem Couple.full (p : Couple A x y E) (z : Vec) :
    E*(z ⬝ᵥ z) + 0.0116*((z ⬝ᵥ z) - (x ⬝ᵥ z)^2 - (y ⬝ᵥ z)^2) ≤ z ⬝ᵥ (A *ᵥ z) := by
  let w := z - (x ⬝ᵥ z) • x - (y ⬝ᵥ z) • y
  have u := p.six
  have v := p.eight
  have e := charge_orth u.charge v.charge (by norm_num)
  have f : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans e
  have t := p.gap w
    (by simp [w,dotProduct_sub,dotProduct_smul,u.unit,e])
    (by simp [w,dotProduct_sub,dotProduct_smul,v.unit,f])
  have h₁ := symm_dot p.symm x z
  have h₂ := symm_dot p.symm y z
  simp only [w,mulVec_sub,mulVec_smul,u.eigen,v.eigen,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,h₁,h₂,u.unit,v.unit,e,f,
    dotProduct_comm z x,dotProduct_comm z y] at t
  linarith only [t]

structure Verified (A : Op Orb) (x y : Vec) (E : ℝ) : Prop extends Couple A x y E where
  close6 : Near Trial.six x E
  close8 : Near Trial.eight y E
  transition : 0.24161 < y ⬝ᵥ (pairD *ᵥ x) ∧ y ⬝ᵥ (pairD *ᵥ x) < 0.24164

variable {U d μ t α : ℝ}

theorem finish (p : Region U d μ t α) (l : Barrier (h U d μ t α)) :
    ∃ x y : Vec, ∃ E : ℝ, Verified (h U d μ t α) x y E := by
  obtain ⟨u,w,e,hu,hw⟩ := partners p
  obtain ⟨r,t,a⟩ := hu.orient Trial.six
  obtain ⟨s,v,b⟩ := hw.orient Trial.eight
  have k := exclude (h_symm ..) l t v
  have g := align k.symm t v (by norm_num) a (Trial.fitSix p) k.above
  have f := align k.symm v t (by norm_num) b (Trial.fitEight p)
    (fun z i j => k.above z j i)
  exact ⟨r,s,e,k,g,f,transition_bound v g f⟩

end Seven
end Plaquette
