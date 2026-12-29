module

public import Plaquette.DimerRead
public import Plaquette.BinPrice
public import Plaquette.SheetWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Contact error, weak-coupling range and the coarser time clock. -/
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
variable {m N : ℕ} {g δ β : ℝ}

theorem relax_g (hi : g ≤ 1/10^1000) : g ≤ 1/10^480 :=
  hi.trans (one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide)))

theorem relax_more (hi : g ≤ 1/10^1000) : g ≤ (1/10^120)^4 := by
  rw [div_pow,one_pow,← pow_mul]
  exact relax_g hi

theorem clock_long (hm : Optic.Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hc : floorTemp n d ≤ β*g^2) : 20000 ≤ β/Optic.unit m δ := by
  rw [le_div_iff₀ hm.upos,Optic.unit,hm.span_eq]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg)
  refine le_trans ?_ ((floor_high n d).trans hc)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le (relax_more hi) 2) (by norm_num)).trans (by norm_num)

theorem clock_fits (hm : Optic.Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (hc : floorTemp n d ≤ β*g^2) : ∃ N, Time.Band.Fits (β/Optic.unit m δ) N :=
  Sheet.fits_exists (clock_long hm hg hi hc)

theorem reading_error [Nonempty κ] {H : Sq κ} (h : H.IsSymm)
    (hm : Optic.Mesh m δ) (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (ht : 80*N ≤ β/Optic.unit m δ) (u : Fin N) (x y : Grid n d) :
    80*(Optic.unit m δ*A.rate g) * |A.readings H β δ m N u u x y| ≤ 0.000001 := by
  have he := Surface.Bins.reading_contact A.l h hm ht u _ _ (A.strand_cost x) (A.strand_cost y)
  refine (mul_le_mul (b:=80*(10^20/80*(420*((1/10^120)^4)^2))) ?_
    (he.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm.small
      (by norm_num : (0:ℝ) ≤ 4)) 6)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Optic.unit,hm.span_eq,rate]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul A.unit_range.2 (pow_le_pow_left₀ hg.le (relax_more hi) 2) (sq_nonneg _) (by norm_num))
    (by norm_num)) (by norm_num)


end ArrayData

end Dimer
end Mol
end Plaquette
