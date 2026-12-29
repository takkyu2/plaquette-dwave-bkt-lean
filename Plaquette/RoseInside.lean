module

public import Plaquette.RosePush
public import Plaquette.RoseGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reflection positivity on the whole real polynomial algebra of one half. -/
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


inductive Inside (p : Bool → I → J) : (Bool → Insert J) → Prop
  | leaf (i : I) : Inside p (single p i)
  | smul (q : ℝ) {X : Bool → Insert J} : Inside p X → Inside p (q • X)
  | sum {E : Type} [Fintype E] (x : E → Bool → Insert J) :
    (∀ i, Inside p (x i)) → Inside p (∑ i, x i)
  | sub {X Y : Bool → Insert J} : Inside p X → Inside p Y → Inside p (X-Y)
  | mul {X Y : Bool → Insert J} : Inside p X → Inside p Y → Inside p (X*Y)

theorem Inside.push (hx : Inside p X) (hy : Print hf l Y u) : ∃ v, Print hf l (Y*X) v := by
  induction hx generalizing Y u with
  | leaf i => exact hy.attach i
  | smul q _ ih =>
    obtain ⟨w,hw⟩ := ih hy
    rw [mul_smul_comm]
    exact ⟨_,hw.smul q⟩
  | sum x _ ih =>
    choose w hw using fun i => ih i hy
    rw [Finset.mul_sum]
    exact ⟨_,Print.sum hw⟩
  | sub _ _ ih ig =>
    obtain ⟨_,hw⟩ := ih hy
    obtain ⟨_,hu⟩ := ig hy
    rw [mul_sub]
    exact ⟨_,hw.sub hu⟩
  | mul _ _ ih ig =>
    obtain ⟨_,hw⟩ := ih hy
    rw [← mul_assoc]
    exact ig hw

variable [Nonempty κ] [Nonempty τ]

theorem Inside.positive (hx : Inside p X) (hf : Frame H F a P D p) (l : List α) (hz : 0 < Z) :
    0 ≤ obs H l F Z (X false * X true) := by
  obtain ⟨w,hw⟩ := hx.push (Print.blank hf l)
  rw [one_mul] at hw
  exact ge_of_tendsto (hw.gram hw Z) (Eventually.of_forall fun n =>
    div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (w n i)) hz.le)

variable {E : Type} [Fintype E]

def panel (p : Bool → I → J) (j : E → I) (u : Line E) := ∑ i, u i • single p (j i)

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem panel_inside (p : Bool → I → J) (j : E → I) (u : Line E) :
    Inside p (panel p j u) := Inside.sum _ fun _ => Inside.smul _ (.leaf _)

end Rose
end Surface
end Plaquette
