module

public import Plaquette.BlurDimer
public import Plaquette.CutBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Low-frequency mass of the transverse spins at a fixed diffusion time in every large enough box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}

namespace ArrayData
variable (A : ArrayData κ n d)


open Optic Crystal.Light
variable {m N k : ℕ} {g δ β : ℝ}
theorem fixed_clock (hm : Optic.Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hc : Blur.threshold k ≤ β*g^2) : 20000 ≤ β/Optic.unit m δ := by
  rw [le_div_iff₀ hm.upos,Optic.unit,hm.span_eq]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
  refine le_trans ?_ ((Blur.threshold_ge k).trans hc)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le (relax_more hi) 2) (by norm_num)).trans (by norm_num)

variable [NeZero n] [Nonempty κ] (F : A.net.Transfer)

theorem fixed_read (hd : 10^24 ≤ d)
    (hκ : (Fintype.card κ:ℝ) ≤ Real.exp (14*Fintype.card (Index n d)))
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : Blur.threshold k ≤ β*g^2)
    (s : Commute (F.total g) A.net.tally)
    (hm : Optic.Mesh m δ) (hr : Time.Band.Fits (β/Optic.unit m δ) N)
    (hir : ∀ f, 80*((N:ℝ)+1)*(Optic.unit m δ*A.rate g)*
      Time.formOf (full (A.readings (F.total g) β δ m (N+1))) (lap f) ≤
        (1.001/4) * (2*n*dir f f)) :
    0.0009 * vol n d ≤ Light.mass (Blur.low k) (spectral (A.bare (F.avg g β))) := by
  have ht : 80*((N+1:ℕ):ℝ) ≤ β/Optic.unit m δ := by simpa only [Nat.cast_add,Nat.cast_one] using hr.left
  have h₀ := (relax_more hi).trans (by norm_num : (1/10^120:ℝ)^4 ≤ 10^(-60:ℤ))
  refine Blur.extract A.lower A.upper hd ((F.total_sym g).smul (Optic.unit m δ))
    (mul_pos hm.upos (A.rate_pos hg)) (A.adjust_sym g) (A.exposure_sym F g m δ)
    hr (A.fixed_duration hm.upos hc hr) (A.read_form (F.total_sym g) β hm)
    hir (A.reading_error (F.total_sym g) hm hg hi ht) (fun x => ?_)
    (A.local_pair F hg.le ((relax_more hi).trans (by norm_num)) hm ?_) (A.fixed_balance F hm.upos hd hκ hg h₀ hb hc s)
  · rw [equal,A.rescale F g β hm.upos]
    exact A.adjust_diag F hg.le h₀ β x
  rw [← le_div_iff₀ hm.upos]
  exact le_trans (by norm_num) (fixed_clock hm hg hi hc)

end ArrayData

end Dimer
end Mol
end Plaquette
