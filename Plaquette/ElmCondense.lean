module

public import Plaquette.ElmSymmetry

/-! A macroscopic eigenpair with signed point-group character and nonzero physical overlap. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Elm

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Sq J} {x y : J → ℝ} {e c : ℝ}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {μ : Op I →ₗ[ℝ] ℝ} {B H : Op I} {v : X → Bool → I}

open Iris.Solid
variable {τ : Bool → I ≃ I} {p : I × I → Prop} [DecidablePred p]

def Condensed (μ : Op I →ₗ[ℝ] ℝ) (F : J → Op I) (D : Op I)
    (v : X → Bool → I) (τ : Bool → I ≃ I) (c : ℝ) :=
  ∃ (e : ℝ) (z : J → ℝ), c ≤ e ∧ z ⬝ᵥ z = 1 ∧ pairDensity μ F *ᵥ z = e • z ∧
    0 < μ (D * (combine F z)ᵀ) ∧ TypeB v τ (combine F z)

theorem condense (hp : Orients p) (hl : Law μ) (hm : Preserves μ H)
    (hs : Nut.Scalar v H) (ht : ∀ b, moveBy (τ b) H = H)
    (D : Op I) (hd : TypeB v τ D) (w : {ij // p ij} → ℝ) (hw : combine (make p) w = D)
    (hw' : 0 < w ⬝ᵥ w) (hc : 0 < c) (ho : c * (w ⬝ᵥ w) ≤ μ (D * Dᵀ)) :
    Condensed μ (make p) D v τ c := by
  rw [← hw] at hd ho
  rw [overlap] at ho
  obtain ⟨e,z,he,hn,hz,hz',hv⟩ := mode_in (density_sym hl _) (invariant hp hm hs ht)
    hd hw' ho
  refine ⟨e,z,he,hn,hz,?_,hv⟩
  rw [← hw,overlap,hz,dotProduct_smul,smul_eq_mul]
  exact mul_pos (hc.trans_le he) hz'

end Elm
end Plaquette
