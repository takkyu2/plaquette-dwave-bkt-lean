module

public import Plaquette.DyadicCost
public import Plaquette.Transmission
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Conversion from reflected trace differences to the real equilibrium
free-energy curvature in exactly the same finite system. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Plaquette
namespace Mirror
open Tensor
variable {ι : Type} [Fintype ι]

def potential (f : ℝ → ℝ) (β : ℝ) (x : ℝ) := -β⁻¹ * Real.log (f x)
def bend (f : ℝ → ℝ) (β : ℝ) := deriv (deriv (potential f β)) 0

theorem curvature {f : ℝ → ℝ} {β : ℝ} (h : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hp : ∀ t, 0 < f t)
    (hz : deriv f 0 = 0) :
    HasDerivAt (deriv (potential f β)) ((-β⁻¹) * (deriv (deriv f) 0 / f 0)) 0 := by
  have df (x : ℝ) : HasDerivAt (potential f β) (-β⁻¹ * (deriv f x / f x)) x :=
    ((h x).hasDerivAt.log (hp x).ne').const_mul _
  rw [show deriv (potential f β) = fun x => -β⁻¹ * (deriv f x / f x) from
    funext fun x => (df x).deriv]
  have hf := ((hd 0).hasDerivAt.fun_div (h 0).hasDerivAt (hp 0).ne').const_mul (-β⁻¹)
  rw [hz,mul_zero,sub_zero] at hf
  have := hp 0
  convert hf using 1
  field_simp

theorem bend_floor {F : Field ι} (hk : Kernel F) {β : ℝ} (hb : 0 < β)
    (h : Differentiable ℝ (read F)) (hd : Differentiable ℝ (deriv (read F)))
    (hp : ∀ x, 0 < read F x) {x : ℝ} (hx : 0 < x) :
    2 * defect F x ≤ β * read F 0 * bend (read F) β * x^2 := by
  have hm : IsLocalMax (read F) 0 :=
    (show IsMaxOn (read F) Set.univ 0 from fun y _ => sub_nonneg.mp (hk.cost y).1).isLocalMax
      (Filter.univ_mem)
  have hz := hm.deriv_eq_zero
  have hf : Differentiable ℝ (defect F) := h.const_sub _
  have he : deriv (defect F) = -deriv (read F) :=
    funext fun y => ((h y).hasDerivAt.const_sub (read F 0)).deriv
  have hz' : deriv (defect F) 0 = 0 := by rw [he,Pi.neg_apply,hz,neg_zero]
  have hh : HasDerivAt (deriv (defect F)) (-deriv (deriv (read F)) 0) 0 := by
    rw [he]
    exact (hd 0).hasDerivAt.neg
  refine (dyadic hf (sub_self _) hz' hh (fun y => (hk.cost y).2) hx).trans_eq ?_
  rw [bend,(curvature h hd hp hz).deriv]
  have := hp 0
  field_simp

open scoped Kronecker

theorem extension {B : Field ι} (h : Waves ι B) :
    ∃ g : ℂ → CM (ι × ι), Differentiable ℂ g ∧ ∀ x : ℝ, g x = B x := by
  induction h with
  | base A k =>
    refine ⟨fun z => Complex.exp ((k:ℂ) * z * Complex.I) • liftR (A ⊗ₖ A),?_,?_⟩
    · fun_prop
    · intro x; simp [wave,phase]
  | add _ _ h₁ h₂ =>
    obtain ⟨f,hf,he⟩ := h₁
    obtain ⟨g,hg,hg'⟩ := h₂
    exact ⟨f+g,hf.add hg,fun x => by rw [Pi.add_apply,he,hg',Pi.add_apply]⟩
  | @scale F a _ _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨fun z => (a:ℂ) • f z,(differentiable_const (a:ℂ)).smul hf,?_⟩
    intro x
    simp only [he,Pi.smul_apply]
    ext i j; simp [Complex.real_smul]

variable [DecidableEq ι]

theorem smooth (A : Sq ι) {B : Field ι} (h : Waves ι B) (β : ℝ) :
    Differentiable ℝ (read (run A B β)) ∧
    Differentiable ℝ (deriv (read (run A B β))) := by
  obtain ⟨g,hg,he⟩ := extension h
  let f (z : ℂ) := (exp ((β:ℂ) • (twin A 0 + g z))).trace
  have hd : Differentiable ℂ f := by
    have hl : Differentiable ℂ (exp : CM (ι × ι) → CM (ι × ι)) :=
      fun a => (exp_analytic (𝕂 := ℂ) a).differentiableAt
    have he := hl.comp ((differentiable_const (β:ℂ)).smul (hg.const_add (twin A 0)))
    exact (traceLinearMap (ι × ι) ℂ ℂ).toContinuousLinearMap.differentiable.comp he
  have hv : read (run A B β) = fun x : ℝ => (f x).re := by
    funext x
    have hs (M : CM (ι × ι)) : (β:ℂ) • M = β • M := by ext; simp [Complex.real_smul]
    simp only [f,read,run,he,hs,twin]
  rw [hv]
  refine ⟨fun x => (hd x).hasDerivAt.real_of_complex.differentiableAt,?_⟩
  rw [show deriv (fun x : ℝ => (f x).re) = fun x : ℝ => (deriv f x).re from
    funext fun x => (hd x).hasDerivAt.real_of_complex.deriv]
  exact fun x => (hd.deriv x).hasDerivAt.real_of_complex.differentiableAt

end Mirror
end Plaquette
