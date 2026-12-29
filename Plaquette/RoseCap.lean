module

public import Plaquette.RoseTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite mesh envelope for the auxiliary symmetric operator. -/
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

theorem Kit.full (h : Kit p j (obs H l F Z) q Q N L X Y O)
    (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (hs : Signals l f q) (hz : 0 < Z) (hq : 0 ≤ Q)
    (he : ∀ n, (kernel l f X Y n)ᵀ = kernel l f X Y n) :
    ∃ c, Ceiling (fun n => Phase.size (kernel l f X Y n *ᵥ slab a l D ∅ n)/Z) c := by
  have hm := h.margin hf hc hs hz hq
  obtain ⟨z,ht,hz⟩ := hm
  refine ⟨_,fun n => -total (obs H l F Z) O O + z n,ht.const_add _,?_⟩
  filter_upwards [hz] with n hn
  have hu := (abs_le.mp hn).2
  rw [valueAt,← mulVec_mulVec,← he n,turn,he n] at hu
  rw [Phase.size]
  linarith only [hu]

omit [DecidableEq E] in
theorem joint_sum (hf : Frame H F a P D p) (hc : ∀ i, Coupled a (f i) (D (j i)))
    (l : List α) (X Y : S × R → Line E) (Z : ℝ) :
    Tendsto (fun n => valueAt (slab a l D ∅ n) Z (kernel l f X Y n)) atTop
      (𝓝 (∑ i, obs H l F Z (stamp p j (X i) (Y i)))) := by
  simp only [kernel,value_sum]
  exact tendsto_finsetSum _ fun i _ => joint_value hf hc l (X i) (Y i) Z

end Rose
end Surface
end Plaquette
