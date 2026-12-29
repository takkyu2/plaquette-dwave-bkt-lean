module

public import Plaquette.RosePrint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Limit of the real Gram matrix for two arbitrary insertion polynomials. -/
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


variable [Nonempty κ] [Nonempty τ]

theorem Print.gram (hx : Print hf l X v) (hy : Print hf l Y u) (Z : ℝ) :
    Tendsto (fun n => (v n ⬝ᵥ u n) / Z) atTop
      (𝓝 (obs H l F Z (X false * Y true))) := by
  obtain ⟨c,hx,_,hv⟩ := hx
  obtain ⟨e,_,hy,hu⟩ := hy
  rw [read,mul_apply_eq_comp,← chart_empty hf.split,hx]
  refine Tendsto.div_const ?_ Z
  simp only [hy,Finset.mul_sum,hv,hu,sum_dotProduct]
  simp only [dotProduct_sum]
  refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => ?_
  have he := (chart_limit hf l s t).const_mul (c s * e t * (-1)^s.card)
  have hp : ((-1:ℝ)^s.card)*(-1)^s.card = 1 := by rw [← mul_pow]; simp
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  convert he using 2
  · rw [mul_assoc (c s * e t),← mul_assoc ((-1:ℝ)^s.card),hp,one_mul]
    ring
  · ring

end Rose
end Surface
end Plaquette
