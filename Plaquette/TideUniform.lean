module

public import Plaquette.TideChange
public import Plaquette.TideAssembly

/-! Transfer of a uniform source estimate from the active labels to a full circle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface.Tide
open Tensor Rose Crystal Crystal.Canopy
set_option synthInstance.maxSize 4096
variable {T W κ α : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d : ℕ} {H : α → Sq κ} {l : List α}
    {F : Grid n d × W → Duo κ α} {U : Pair T} {P Z : ℝ}

theorem uniform_patch (e : T ↪ W)
    (h : UniformBound H l (F ∘ attach _ e) (Rose.tint U) P Z) :
    UniformBound H l F (Rose.tint (patch e U)) P Z where
  cost := h.cost
  part := h.part
  bound v z := by
    let f := fun (i : Canopy.Part) (_ : Grid n d) => z i
    have ho : ∀ j : Grid n d × W, (∀ i, attach _ e i ≠ j) →
        value v f (Rose.tint (patch e U)) j = 0 := by
      rintro ⟨x,w⟩ hj
      have he : ∀ t, e t ≠ w := by
        rintro t rfl
        exact hj (x,t) rfl
      simp [value,Canopy.mask,Rose.tint,dye,off_patch he]
    have he : value v f (Rose.tint (patch e U)) ∘ attach _ e = value v f (Rose.tint U) := by
      funext i
      simp [attach,value,Canopy.mask,Rose.tint,on_patch]
    have hs (i : Bool) : ∑ t, ‖Rose.tint (patch e U) i t‖ = ∑ t, ‖Rose.tint U i t‖ :=
      patch_sum e U (fun u => ‖dye i (u i)‖) (by simp [dye_norm])
    rw [supported _ _ _ _ _ ho,he]
    simpa only [Canopy.mass,hs] using h.bound v z

end Surface.Tide
end Plaquette
