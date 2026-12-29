module

public import Plaquette.ElmState
public import Plaquette.ElmMode
import Mathlib.Tactic.NormNum

/-! Spin and spatial characters inside the cyclic space of the pair probe. -/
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

def TypeB (v : X → Bool → I) (τ : Bool → I ≃ I) (B : Op I) :=
  Nut.Scalar v B ∧ ∀ b, moveBy (τ b) B = Iris.parity b • B

theorem TypeB.scale (hb : TypeB v τ B) (r : ℝ) : TypeB v τ (r • B) := by
  refine ⟨hb.1.scale _,fun b => ?_⟩
  rw [map_smul,hb.2 b,smul_comm]

theorem TypeB.sub {C : Op I} (hb : TypeB v τ B) (hc : TypeB v τ C) :
    TypeB v τ (B-C) := by
  refine ⟨hb.1.sub hc.1,fun b => ?_⟩
  rw [map_sub,hb.2 b,hc.2 b,smul_sub]

theorem TypeB.transform (hb : TypeB v τ B) (hm : Preserves μ H)
    (hs : Nut.Scalar v H) (ht : ∀ b, moveBy (τ b) H = H) :
    TypeB v τ (Elm.transform μ B) :=
  ⟨spin_step hm hs hb.1,fun b => carry (τ b) (hm.natural _ (ht b)) (hb.2 b)⟩

theorem invariant (hp : Orients p) (hm : Preserves μ H)
    (hs : Nut.Scalar v H) (ht : ∀ b, moveBy (τ b) H = H) :
    Invariant (pairDensity μ (make p)) (fun z => TypeB v τ (combine (make p) z)) where
  sub := by
    intro x y hx hy
    rw [combine_sub]
    exact hx.sub hy
  scale := by
    intro x hx r
    rw [combine_scale]
    exact hx.scale _
  next := by
    intro z hz
    have hh := (hz.transform hm hs ht).scale (2:ℝ)⁻¹
    rwa [← transport p hp,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hh

end Elm
end Plaquette
