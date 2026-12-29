module

public import Plaquette.RoseMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Symmetric and skew real forms of the surface inequality. -/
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

variable {E : Type} [Fintype E] [DecidableEq E]
    {j : E → I} {f : E → Bool → Signal C α} {q : ℝ}
variable {S R : Type} [Fintype S] [Fintype R] {N Q : ℝ}
    {X Y : S × R → Line E} {O : Block S J} {φ : Form J} {L : S → E → Prop}

variable [Nonempty κ] [Nonempty τ]

theorem Kit.upper (h : Kit p j (obs H l F Z) q Q N L X Y O)
    (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (hs : Signals l f q) (hz : 0 < Z) (hq : 0 ≤ Q)
    (he : ∀ n, (kernel l f X Y n)ᵀ = kernel l f X Y n) :
    total (obs H l F Z) O O ≤ tol S R Q N := by
  have hm := h.margin hf hc hs hz hq
  rw [← neg_neg (total (obs H l F Z) O O)]
  apply hm.positive
  intro n
  rw [valueAt,← mulVec_mulVec,← he n,turn,he n]
  exact div_nonneg (positive_dot _) hz.le

theorem Kit.skew (h : Kit p j (obs H l F Z) q Q N L X Y O)
    (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (hs : Signals l f q) (hz : 0 < Z) (hq : 0 ≤ Q)
    (he : ∀ n, (kernel l f X Y n)ᵀ = -kernel l f X Y n) :
    Ceiling (fun n => ((kernel l f X Y n *ᵥ slab a l D ∅ n) ⬝ᵥ
      (kernel l f X Y n *ᵥ slab a l D ∅ n)) / Z)
      (total (obs H l F Z) O O + tol S R Q N) := by
  have hm := (h.margin hf hc hs hz hq).ceiling
  rw [neg_neg] at hm
  convert hm using 1
  funext n
  rw [valueAt,← mulVec_mulVec,← neg_div,← neg_dotProduct,← neg_mulVec,← he,turn]

end Rose
end Surface
end Plaquette
