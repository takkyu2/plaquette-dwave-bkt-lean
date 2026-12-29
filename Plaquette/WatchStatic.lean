module

public import Plaquette.WatchPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Pass from static order to a macroscopic time average for the cut reflection. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Crystal.Light (vol vol_pos)

variable [Nonempty κ] (A : ArrayData κ n d) (F : A.net.Transfer)

theorem static (hg : 0 < g) (hi : g ≤ 10^(-60:ℤ)) (hb : 0 < β)
    (h : 0.0009*vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (F.avg g β) x y) :
    0.00089 ≤ F.avg g β (mix (spread n d) (A.adjust g)*mix (spread n d) (A.adjust g)) := by
  have hp := vol_pos n d
  have he : 0.0009 ≤ F.avg g β (mix (spread n d) A.east*mix (spread n d) A.east) := by
    simp only [mix,spread,← smul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,
      Matrix.mul_sum,map_smul,map_sum,smul_eq_mul]
    field_simp
    rw [sum_comm]
    unfold ArrayData.bare at h
    linarith only [h]
  have hd := mix_diff (spread n d) (A.adjust_error hg.le)
  have hx := mix_cap (spread n d) (A.east_norm)
  have hy := mix_cap (spread n d) (A.adjust_norm hg.le hi)
  rw [spread_mass,one_mul] at hd hx hy
  have ht := Time.pair_diff (F.total_sym g) le_rfl hb.le hd hd hx hy
  rw [Time.pair_zero,Time.pair_zero] at ht
  change |F.avg g β _ - F.avg g β _| ≤ _ at ht
  norm_num at hi
  linarith only [he,(abs_le.mp ht).1,hi]

variable (w : Window N m δ β)
include w

theorem long_lower (hg : 0 < g) (hi : g ≤ 1/10^1000) (hb : 0 < β) (hc : 1 ≤ β*g^2)
    (hu : β*g^2 ≤ vol n d / 10^20)
    (h : 0.0009*vol n d ^ 2 ≤ ∑ x, ∑ y, A.bare (F.avg g β) x y) :
    0.0008 ≤ formOf (Light.full (A.readings (F.total g) β δ m N)) (spread n d) := by
  have hi' := (ArrayData.relax_more hi).trans (by norm_num : ((1:ℝ)/10^120)^4 ≤ 10^(-60:ℤ))
  have ht := w.mesh.upos
  have hp := vol_pos n d
  have hs := mean_min ((F.total_sym g).smul (Optic.unit m δ)) w.many
    (div_pos hb ht) (mix_tr (spread n d) (A.adjust_sym g))
  rw [A.rescale F _ _ ht,double,lie_scale,lie_smul,map_smul,smul_eq_mul,← double] at hs
  have hd := spread_double A F hg hi' hb hc
  have hstep := (le_div_iff₀ ht).mp w.le
  have he := mean_watch w A F hg hi hc (spread n d)
  rw [spread_mass] at he
  have hx : 80*N/6*(Optic.unit m δ*(10^8*g^2 / vol n d)) ≤ 1/10^10 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hstep (sq_nonneg g),hu,hp]
  linarith only [hs,hx,static A F hg hi' hb h,(abs_le.mp he).1,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd ht.le)
      (show 0 ≤ 80*(N:ℝ)/6 by positivity)]

theorem long_upper (hg : 0 < g) (hi : g ≤ 1/10^1000) (hc : 1 ≤ β*g^2)
    {v : Grid n d → ℝ} (hv : Time.mass v = 1) :
    formOf (Light.full (A.readings (F.total g) β δ m N)) v ≤ 1.001 := by
  have hi' := (ArrayData.relax_more hi).trans (by norm_num : ((1:ℝ)/10^120)^4 ≤ 10^(-60:ℤ))
  have hs := mean_max ((F.total_sym g).smul (Optic.unit m δ)) w.many w.le
    (mix_tr v (A.adjust_sym g))
  rw [A.rescale F _ _ w.mesh.upos] at hs
  have he := mean_watch w A F hg hi hc v
  have hy := mix_cap v (A.adjust_norm hg.le hi')
  rw [hv] at he hy
  have ht := hs.trans ((le_abs_self _).trans (((F.law g β).bound _).trans (product_le hy hy)))
  linarith only [ht,(abs_le.mp he).2]

end Fold


end Dimer
end Mol
end Plaquette
