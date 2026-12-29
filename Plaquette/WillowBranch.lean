module

public import Plaquette.WillowTilt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analytic response of the simple top level in the reflected representation. -/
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

omit [Fintype κ] in
theorem jets (A : Sq κ) (T : ι → Sq κ) (r w : ι → ℝ) (a b : κ × κ) :
    Jet (fun t => tilted A T r w t a b) (liftR (Cedar.lift A T r) a b)
      (liftR (term T r w) a b) (liftR (term T r (w*w)) a b) := by
  have hh := (Jet.const (liftR (A ⊗ₖ 1 + 1 ⊗ₖ A) a b)).add
    (Jet.sum univ fun i => jet_exp (r i) (w i) ((T i ⊗ₖ T i) a b))
  simp only [tilted,Cedar.lift,term,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,
    liftR_apply,smul_eq_mul,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,zero_add] at hh ⊢
  exact hh

theorem top [Nonempty κ] (hs : (Cedar.lift A T r).IsSymm)
    (hr : ∀ i, 0 < r i) (hg : Generates A T) (hc : C.PosDef) (he : action A T r C = e • C) :
    Birch.Top (Cedar.lift A T r) C.vec e where
  symm := hs
  ne := (dotProduct_self_eq_zero.not.mpr (vec_eq_zero_iff.not.mpr hc.isUnit.ne_zero))
  eig := by rw [unfold_vec,he,vec_smul]
  order := by
    intro y hy u hu hl
    obtain ⟨Y,rfl⟩ := vec_bijective.surjective y
    rw [unfold_vec,← vec_smul,vec_inj] at hu
    obtain ⟨he',z,rfl⟩ := simple hs hr hg hc he (vec_eq_zero_iff.not.mp hy) hu hl
    exact ⟨he',z,vec_smul ..⟩

theorem quadratic (hs : (Cedar.lift A T r).IsSymm)
    (hr : ∀ i, 0 < r i) (hc : C.PosDef) (he : action A T r C = e • C)
    (ho : Obstruction A T w) (hb : Birch.Top (Cedar.lift A T r) C.vec e)
    (ht : ∀ t, (tilted A T r w t)ᵀ = tilted A T r w (-t))
    {u : ℂ → ℂ} {v : ℂ → (κ × κ) → ℂ}
    (h : Branch (tilted A T r w) (col C.vec) e u v) : 0 < (deriv (deriv u) 0).re := by
  obtain ⟨y,hy,hz⟩ := h.real_equations ht hb (jets A T r w)
  obtain ⟨Y,rfl⟩ := vec_bijective.surjective y
  rw [unfold_vec,term_vec,← vec_add,← vec_smul,vec_inj] at hy
  rw [term_vec,term_vec,vec_dotProduct_vec,vec_dotProduct_vec] at hz
  have hp := positive hs hr hc he ho (Y:=Y) hy
  exact pos_of_mul_pos_left (hp.trans_eq hz) (quad_self _)

end Willow
end Plaquette
