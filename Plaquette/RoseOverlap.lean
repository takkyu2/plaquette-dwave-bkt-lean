module

public import Plaquette.RosePress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Surface vectors for the normalized moments of one and two split bilinears. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {I J κ C α τ : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype J] [Fintype τ] [DecidableEq τ]
    {H : α → Sq τ} {l : List α} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J} {Z : ℝ}

variable {X Y : Bool → Insert J} {v u : Atlas C l} {hf : Frame H F a P D p}

variable {E : Type} [Fintype E] [DecidableEq E]
    {j : E → I} {f : E → Bool → Signal C α} {q : ℝ}

variable [Nonempty κ] [Nonempty τ]
omit [DecidableEq E]

theorem one_limit (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (l : List α) (u v : Line E) (Z : ℝ) :
    Tendsto (fun n => ((press l f u n *ᵥ slab a l D ∅ n) ⬝ᵥ
      (press l f v n *ᵥ slab a l D ∅ n)) / Z) atTop
      (𝓝 (obs H l F Z (stamp p j u v))) := by
  have hh := Print.blank hf l
  simpa only [one_mul,stamp] using (hh.send hc u).gram (hh.send hc v) Z

theorem two_limit (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (l : List α) (u v w z : Line E) (Z : ℝ) :
    Tendsto (fun n => ((press l f u n *ᵥ press l f w n *ᵥ slab a l D ∅ n) ⬝ᵥ
      (press l f v n *ᵥ press l f z n *ᵥ slab a l D ∅ n)) / Z) atTop
      (𝓝 (obs H l F Z (stamp p j u v * stamp p j w z))) := by
  have hh := Print.blank hf l
  rw [stamp_mul]
  simpa only [one_mul] using ((hh.send hc w).send hc u).gram ((hh.send hc z).send hc v) Z

end Rose
end Surface
end Plaquette
