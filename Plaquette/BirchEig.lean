module

public import Plaquette.BirchIFT
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The normalized eigenpair equation has invertible linearization at a simple level. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {A : ℂ → Matrix ι ι ℂ} {x : ι → ℂ} {e : ℂ}

structure Simple (B : Matrix ι ι ℂ) (x : ι → ℂ) (e : ℂ) : Prop where
  symm : Bᵀ = B
  norm : x ⬝ᵥ x ≠ 0
  eig : B *ᵥ x = e • x
  line : ∀ y, B *ᵥ y = e • y → ∃ t : ℂ, y = t • x

theorem Simple.test {B : Matrix ι ι ℂ} (h : Simple B x e)
    (u : ℂ) (v : ι → ℂ) (h₀ : x ⬝ᵥ v = 0)
    (h₁ : B *ᵥ v = u • x + e • v) : (u,v) = 0 := by
  have hi := congrArg (fun y => x ⬝ᵥ y) h₁
  simp only [dotProduct_mulVec,← mulVec_transpose,h.symm,h.eig,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul,h₀,mul_zero,add_zero] at hi
  obtain rfl := (mul_eq_zero.mp hi.symm).resolve_right h.norm
  rw [zero_smul,zero_add] at h₁
  obtain ⟨z,rfl⟩ := h.line v h₁
  rw [dotProduct_smul,smul_eq_mul] at h₀
  rw [(mul_eq_zero.mp h₀).resolve_right h.norm,zero_smul]
  rfl

def system (A : ℂ → Matrix ι ι ℂ) (x : ι → ℂ) (p : ℂ × ℂ × (ι → ℂ)) :=
  (x ⬝ᵥ p.2.2,A p.1 *ᵥ p.2.2 - p.2.1 • p.2.2)

theorem Simple.kernel (h : Simple (A 0) x e) (y : ℂ × (ι → ℂ))
    (h₀ : HasDerivAt (fun t : ℂ => system A x (0,(e,x) + t • y)) 0 0) : y = 0 := by
  obtain ⟨u,v⟩ := y
  have dl {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : E) :
      HasDerivAt (fun t : ℂ => a+t • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const b).const_add a
  have hh := (dl (x ⬝ᵥ x) (x ⬝ᵥ v)).prodMk
    ((dl (A 0 *ᵥ x) (A 0 *ᵥ v)).sub ((dl e u).smul (dl x v)))
  simp only [system,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,dotProduct_add,
    dotProduct_smul,mulVec_add,mulVec_smul] at h₀
  have hv := hh.unique h₀
  simp only [zero_smul,add_zero,Prod.mk_eq_zero,sub_eq_zero] at hv
  apply h.test u v hv.1
  exact hv.2.trans (add_comm ..)

end Birch
end Plaquette
