module

public import Plaquette.BirchSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reciprocity and the first two differentiated eigenvalue equations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {A : ℂ → Matrix ι ι ℂ} {x : ι → ℂ} {e : ℂ}

variable {u : ℂ → ℂ} {v : ℂ → ι → ℂ}

theorem Branch.pairing (h : Branch A x e u v) (hx : x ⬝ᵥ x ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), (v (-z)) ⬝ᵥ v z ≠ 0 := by
  have hm := h.column.continuousAt
  have ht : Tendsto (fun z => (v (-z)) ⬝ᵥ v z) (𝓝 (0:ℂ)) (𝓝 (x ⬝ᵥ x)) := by
    have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).neg
    have hp : Continuous (fun a : (ι → ℂ) × (ι → ℂ) => a.1 ⬝ᵥ a.2) := by
      unfold dotProduct; fun_prop
    simpa only [Function.comp_def,h.first] using hp.continuousAt.tendsto.comp
      ((hm.tendsto.comp ht).prodMk_nhds hm.tendsto)
  exact ht.eventually (isOpen_ne.mem_nhds hx)

theorem Branch.even (h : Branch A x e u v) (hx : x ⬝ᵥ x ≠ 0)
    (hr : ∀ z, (A z)ᵀ = A (-z)) : (fun z => u (-z)) =ᶠ[𝓝 0] u := by
  have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).neg
  filter_upwards [h.eig,hn.eventually h.eig,h.pairing hx] with z hz hv hh
  have hu := dotProduct_mulVec (v (-z)) (A z) (v z)
  rw [← mulVec_transpose,hr,hv,hz,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hu
  exact mul_right_cancel₀ hh hu.symm

theorem Branch.first_zero (h : Branch A x e u v) (hx : x ⬝ᵥ x ≠ 0)
    (hr : ∀ z, (A z)ᵀ = A (-z)) : deriv u 0 = 0 := by
  have hu := h.level.differentiableAt.hasDerivAt
  have hd := hu.comp_of_eq (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg (by simp)
  have he := (h.even hx hr).deriv_eq
  rw [show deriv (fun z => u (-z)) 0 = _ from hd.deriv,mul_neg_one] at he
  exact neg_eq_self.mp he

theorem Branch.second {B C D : Matrix ι ι ℂ} (h : Branch A x e u v)
    (ha : ∀ i j, Jet (fun t => A t i j) (B i j) (C i j) (D i j)) (h₀ : deriv u 0 = 0) :
    ∃ y z : ι → ℂ, C *ᵥ x + B *ᵥ y = e • y ∧
      D *ᵥ x + (2:ℂ) • (C *ᵥ y) + B *ᵥ z = deriv (deriv u) 0 • x + e • z := by
  let y := fun j => deriv (fun t => v t j) 0
  let z := fun j => deriv (deriv (fun t => v t j)) 0
  have hv (j) : Jet (fun t => v t j) (x j) (y j) (z j) :=
    ⟨entry h.column j,congrFun h.first j,rfl,rfl⟩
  have ht (i) := (coordinates ha hv i).same ((analytic h.level).mul (hv i))
    (h.eig.mono fun t ht => congrFun ht i)
  simp only [h₀,h.base,zero_mul,mul_zero,add_zero,zero_add] at ht
  exact ⟨y,z,funext fun i => (ht i).1,funext fun i => (ht i).2⟩

end Birch
end Plaquette
