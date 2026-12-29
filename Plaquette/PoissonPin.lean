module

public import Plaquette.IntegerPair
public import Plaquette.SquarePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The shifted gradient Gaussian equals a convergent Fourier series over neutral integer charges. The constant depends only on the covariance and the size. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


open Jacobi
def thetaPrice (K : ℝ) (f : Face n) (h : Pinned n) :=
  Complex.exp ((↑(-Jacobi.q (lap n) (castH h+f)/(2*K)):ℂ))
def vortex (K : ℝ) (f : Face n) (m : NeutralZ n) :=
  Complex.exp ((↑(-2*Real.pi^2*K*Jacobi.q (inverseL n) (chargeZ m):ℝ):ℂ) -
    (↑(2*Real.pi*(chargeZ m ⬝ᵥ f):ℝ):ℂ)*Complex.I)

def meshA (n : ℕ) (K : ℝ) := (2*Real.pi*K)⁻¹ • form n
def meshB (n : ℕ) (K : ℝ) := (2*Real.pi*K) • invForm n

variable {K : ℝ}

theorem mesh_nice (n : ℕ) (hk : 0 < K) : Nice (meshA n K) := by
  refine ⟨?_,fun x hx => ?_⟩
  · unfold meshA Matrix.IsSymm
    rw [transpose_smul,(punctured n).1.eq]
  rw [meshA,Jacobi.q,smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_pos (by positivity) ((punctured n).2 x hx)

theorem mesh_inv (n : ℕ) (hk : 0 < K) : Inverts (meshA n K) (meshB n K) := by
  intro x
  have h : 2*Real.pi*K ≠ 0 := by positivity
  rw [meshA,meshB,smul_mulVec,smul_mulVec,mulVec_smul,inverse_punctured n,inv_smul_smul₀ h]

theorem mesh_real (hk : 0 < K) (f : Face n) :
    wave (meshA n K) (read (gauge f)) 0 = thetaPrice K f ∘ pinIndex n := by
  funext k
  have he : castH (pinIndex n k)+gauge f = gauge (castH (pinIndex n k)+f) := by
    simp only [gauge,Pi.add_apply,show castH (pinIndex n k) 0 = 0 by
      rw [castH,(pinIndex n k).property,Int.cast_zero],zero_add,add_sub_assoc]
  rw [wave,dotProduct_zero,meshA,Jacobi.q,smul_mulVec,dotProduct_smul,smul_eq_mul,← Jacobi.q,form,
    mul_form,mulVec_add,pin_cast,pin_gauge,he,gauge_q,Function.comp_apply,piece,thetaPrice]
  rw [mul_zero,Complex.ofReal_zero,zero_mul,add_zero]
  congr 2
  have hp := Real.pi_pos
  field_simp

theorem mesh_dual (K : ℝ) (f : Face n) :
    dual (meshB n K) (read (gauge f)) 0 = vortex K f ∘ dualIndex n := by
  funext k
  have he : z k ⬝ᵥ read (gauge f) = -(chargeZ (dualIndex n k) ⬝ᵥ f) := by
    rw [← neutral_read,dotProduct_mulVec,vecMul_transpose,neutral_cast,neg_dotProduct]
  rw [dual,sub_zero,he,meshB,Jacobi.q,smul_mulVec,dotProduct_smul,smul_eq_mul,← Jacobi.q,invForm,
    mul_form,neutral_cast,Jacobi.q,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,
    Function.comp_apply,piece,vortex,Jacobi.q]
  congr 1
  push_cast
  ring

theorem pin_sum (hk : 0 < K) (f : Face n) : Summable (thetaPrice K f) :=
  (pinIndex n).summable_iff.mp (by rw [← mesh_real hk]; exact wave_sum (mesh_nice n hk) _ _)

theorem vortex_sum (hk : 0 < K) (f : Face n) : Summable (vortex K f) :=
  (dualIndex n).summable_iff.mp (by
    rw [← mesh_dual]
    exact dual_sum ((mesh_nice n hk).inv (mesh_inv n hk)) _ _)

theorem poisson_pin (n : ℕ) (hk : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Face n,
      (∑' h, thetaPrice K f h) = (c:ℂ)*(∑' m, vortex K f m) := by
  obtain ⟨c,hc,hh⟩ := Jacobi.formula (mesh_nice n hk) (mesh_inv n hk)
  refine ⟨c,hc,fun f => ?_⟩
  have he := hh (read (gauge f)) 0
  rw [mesh_real hk,mesh_dual] at he
  rw [← (pinIndex n).tsum_eq,← (dualIndex n).tsum_eq]
  exact he

end Height
end Plaquette
