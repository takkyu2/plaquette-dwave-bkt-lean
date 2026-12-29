module

public import Plaquette.WillowStrict
public import Plaquette.BirchReal
public import Plaquette.MirrorExp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analytically continue the two reflected electronic faces by their transfer charges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Willow
open Cedar
set_option synthInstance.maxSize 4096

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {A C D X : Sq κ} {T : ι → Sq κ} {r w : ι → ℝ} {e : ℝ}

open Birch
open Mirror (phase wave twin)

def tilted (A : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) (z : ℂ) : CM (κ × κ) :=
  liftR (A ⊗ₖ 1 + 1 ⊗ₖ A) + ∑ i, r i • (Complex.exp (w i * z) • liftR (T i ⊗ₖ T i))

def term (T : ι → Sq κ) (r w : ι → ℝ) : Sq (κ × κ) :=
  ∑ i, r i • (w i • (T i ⊗ₖ T i))

omit [DecidableEq κ] in
theorem term_vec (T : ι → Sq κ) (r w : ι → ℝ) (Y : Sq κ) :
    term T r w *ᵥ Y.vec = (changeAt T r w Y).vec := by
  simp only [term,changeAt,sum_mulVec,smul_mulVec,kronecker_mulVec_vec,vec_sum,vec_smul]

omit [Fintype κ] in
theorem physical (A : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) (θ : ℝ) :
    tilted A T r w ((θ:ℂ)*Complex.I) = twin A θ + ∑ i, r i • wave (T i) (w i) θ := by
  simp only [tilted,wave,phase,twin,Complex.ofReal_mul,mul_assoc]

omit [Fintype κ] in
theorem untilted (A : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) :
    tilted A T r w 0 = liftR (Cedar.lift A T r) := by
  simp only [tilted,Cedar.lift,mul_zero,Complex.exp_zero,one_smul,liftR_add,liftR_sum,
    Mirror.liftR_smul]

theorem jet_exp (a b c : ℝ) :
    Jet (fun z => a • (Complex.exp (b*z) • (c:ℂ))) (↑(a*c)) (↑(a*(b*c))) (↑(a*(b*b*c))) := by
  have hd (z : ℂ) : HasDerivAt (fun t : ℂ => Complex.exp (b*t))
      (Complex.exp (b*z)*b) z := by
    simpa using ((hasDerivAt_id' z).const_mul (b:ℂ)).cexp
  have hh : Jet (fun z : ℂ => Complex.exp (b*z)) 1 b (↑(b*b)) := by
    have he := funext fun z => (hd z).deriv
    refine ⟨by fun_prop,by simp,by simp [he],?_⟩
    rw [he,((hd 0).mul_const (b:ℂ)).deriv]
    simp
  simpa only [Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,mul_one,one_mul,zero_mul,
    mul_zero,zero_add,add_zero] using (Jet.const (a:ℂ)).mul (hh.mul (Jet.const (c:ℂ)))

end Willow
end Plaquette
