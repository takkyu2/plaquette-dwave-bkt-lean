module

public import Plaquette.AshSquare
public import Plaquette.AshDimer
public import Plaquette.DimerBridge
public import Plaquette.CrystalBridge

/-! Reading a symmetry-selected eigenmode in the standalone electron specification. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Ash
open Crystal Iris.Solid Elm
set_option synthInstance.maxSize 4096
variable {n d : ℕ} {g δ c β : ℝ}

open scoped Plaquette.Seven
set_option maxHeartbeats 1000000

variable {I X J : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype J]
  {v : X → Bool → I} {f : Bool → X → X} {D H : Op I}
  {F : J → Op I} {τ : Bool → I ≃ I} {μ : Op I →ₗ[ℝ] ℝ}

theorem selected (ht : ∀ b, moveBy (τ b) H = H)
    (hf : ∀ b x s, τ b (v x s) = v (f b x) s) (hd : TypeB v τ D)
    (h : Condensed μ F D v τ c) : Spec.Result.Selected H v f D F c μ := by
  obtain ⟨e,z,he,hn,hz,hp,hs,hm⟩ := h
  refine ⟨e,z,he,hn,hz,hp,hs,fun b =>
    ⟨moveBy (τ b),faithful _,transposeBy _,?_,ht b,hd.2 b,hm b⟩⟩
  intro x s
  exact (creation _ _).trans (congrArg (create order) (hf b x s))

theorem vector (h : Nut.Pure v H) : ∃ x, Spec.Result.GroundAt H v x := by
  obtain ⟨e,x,he,hn,hs⟩ := h
  exact ⟨x,⟨e,he⟩,hn,hs⟩

theorem assemble (hs : H.IsSymm) (hv : Nut.Pure v H) (cold : ℝ → Prop)
    (hβ : ∀ β : ℝ, cold β → Spec.Result.Selected H v f D F c (Time.state H β))
    (h₀ : Spec.Result.Selected H v f D F c (Time.bottom hs)) :
    Spec.Result.Condensate H v f D F c cold := by
  obtain ⟨x,hx⟩ := vector hv
  obtain ⟨e,_,_,_,_,hl⟩ := hx.1
  refine ⟨hβ,x,hx,?_⟩
  have he : (fun B => x ⬝ᵥ B *ᵥ x) = ⇑(Time.bottom hs) := by
    funext B
    exact tendsto_nhds_unique (hl B) (Time.zero_temperature hs B)
  rwa [he]

theorem physical_ground : Spec.Result.GroundState := by
  refine ⟨fun _ _ M hn he δ _ hg => vector (Nut.square hn he M δ hg),?_⟩
  intro n U d μ t α r ξ ζ hP L hd he g hg
  rw [Mol.Dimer.Direct.direct_h]
  exact vector (Mol.Dimer.Fold.dimer_pure (Mol.Dimer.Direct.genuine hP) hg hd he)

end Ash
end Plaquette
