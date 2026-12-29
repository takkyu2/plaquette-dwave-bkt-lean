module

public import Plaquette.DimerCondense
public import Plaquette.AuroraBill
public import Plaquette.AuroraMiddle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The microscopic low-temperature estimate without an auxiliary large thermal factor. -/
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
variable [NeZero n] [Nonempty κ] {m N : ℕ} {g δ β : ℝ} (F : A.net.Transfer)


open Crystal.Light.Aurora

omit [NeZero n] in
theorem warm_clock (hm : Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hc : start n d ≤ β*g^2) : 20000 ≤ β/Optic.unit m δ := by
  rw [le_div_iff₀ hm.upos,Optic.unit,hm.span_eq]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
  refine le_trans ?_ ((hot n d).trans hc)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le (relax_more hi) 2) (by norm_num)).trans
    (by norm_num)

theorem warm_order (hd : 10^24 ≤ d)
    (hκ : (Fintype.card κ:ℝ) ≤ Real.exp (14*Fintype.card (Index n d)))
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : start n d ≤ β*g^2)
    (s : Commute (F.total g) A.net.tally)
    (hm : Optic.Mesh m δ) (hr : Time.Band.Fits (β/Optic.unit m δ) N)
    (hir : ∀ f, 80*((N:ℝ)+1)*(Optic.unit m δ*A.rate g)*
      Time.formOf (full (A.readings (F.total g) β δ m (N+1))) (lap f) ≤
        (1.001/4) * (2*n*dir f f)) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (F.avg g β) x y := by
  have hu : g ≤ 1/10^120 := (relax_more hi).trans (by norm_num)
  have ht : 10000*Optic.unit m δ ≤ β :=
    (le_div_iff₀ hm.upos).mp ((by norm_num : (10000:ℝ) ≤ 20000).trans (warm_clock hm hg hi hc))
  have hs := hu.trans (by norm_num : (1:ℝ)/10^120 ≤ 10^(-60:ℤ))
  exact Aurora.extract A.lower A.upper hd ((F.total_sym g).smul (Optic.unit m δ))
    (mul_pos hm.upos (A.rate_pos hg)) (A.adjust_sym g) (A.exposure_sym F g m δ) hr
    (A.warm_duration hm.upos hc hr) (A.read_form (F.total_sym g) β hm) hir
    (A.reading_error (F.total_sym g) hm hg hi
      (by simpa only [Nat.cast_add,Nat.cast_one] using hr.left))
    (A.replace_center F hg.le hu hm ht) (A.local_pair F hg.le hu hm ht)
    (A.warm_balance F hm.upos hd hκ hg hs hb hc s)

end ArrayData

end Dimer
end Mol
end Plaquette
