module

public import Plaquette.TideMask
public import Plaquette.RoseApart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Embedding all components of the plane and uniform spatial probes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


open Rose Crystal Canopy
variable {T W S X : Type} {e : T ↪ W} {U : Pair T} {a : S → (T ↪ W)} {n d : ℕ}

variable [Fintype T] [Fintype W] [DecidableEq W]

theorem along [Fintype X] [DecidableEq X] (e : T ↪ W) (U : Pair T) (f : X → ℝ) (b : Bool) :
    act (Rose.line (patch e U) f b) = smear (Tide.attach X e) (Rose.line U f b) := by
  refine restrict_act _ _ _ (fun i => ?_) ?_
  · simp only [Rose.line,Tide.attach,Function.Embedding.coeFn_mk,on_patch]
  rintro ⟨x,w⟩ h
  have he : ∀ t, e t ≠ w := fun t ht => h (x,t) (Prod.ext rfl ht)
  simp [Rose.line,off_patch he]

theorem carry (a : S → (T ↪ W)) (U : Pair T) (i : Fin n) (d : ℕ) :
    Transport (planes i d (fun s => patch (a s) U))
      (fun s => Tide.attach (Grid n d) (a s)) (layers i d U) :=
  fun s k b => along (a s) U (Layer.plane i k) b

variable {R : ℕ} {x : Fin R → γ → α} {p : List α} {a : Fin R → (T ↪ W)}
    {K : Sq κ} {D : α → ℝ} {w : γ → ℝ}
    {A : Grid n d × T → Duo κ γ} {v q : List γ}
    {G : Grid n d × W → Duo κ α} {l : List α}

theorem Series.reading [Nonempty κ] [DecidableEq T]
    (h : Series G D l A w v (fun s => Tide.attach (Grid n d) (a s)) x p) (K : Sq κ) (Z : ℝ)
    (ht : (l.map D).sum = ((q ++ v).map w).sum) (hq : Off A q) (s : Fin R) (U : Pair T) :
    Rose.signal (obs (stage K D) l G Z) (patch (a s) U) =
      Rose.signal (obs (stage K w) (q ++ v) A Z) U := by
  have he : act (flatLine n d (patch (a s) U) false) =
      smear (Tide.attach (Grid n d) (a s)) (flatLine n d U false) :=
    along (a s) U (fun _ : Grid n d => (volume n d)⁻¹) false
  rw [Rose.signal,Rose.signal,he,h.mean K Z ht hq]

end Tide
end Surface
end Plaquette
