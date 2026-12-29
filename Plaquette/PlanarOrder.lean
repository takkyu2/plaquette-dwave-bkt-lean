module

public import Plaquette.GlidePair
public import Plaquette.PlaneTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Pointwise lower bound for the Hubbard pair. No cutoff on the volume at fixed distance. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Surface
variable {N : ℕ} {g β : ℝ}


open Time
variable (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)

open Time.Band
namespace Sheet


theorem step_tail (a : Fin n) (x z : Grid n d) :
    x + step a z = step a (x+z) := by
  funext j; simp only [step,Pi.add_apply]; split <;> abel

theorem d_translate (hd' : 0 < d) (hn' : 64 + 2*n ≤ 70) (g β : ℝ)
    {x y : Grid n d} (h : x ≠ y) (z : Grid n d) :
    dCorr g β (x+z) (y+z) = dCorr g β x y := by
  let f (z : Grid n d) := dCorr g β (x+z) (y+z)
  suffices he : f z = f 0 by simpa only [f,add_zero] using he
  apply fixed_dirs
  intro i w
  simp only [f,step_tail]
  exact shift_pair i hd' hn' g β (fun e => h (add_right_cancel e))

end Sheet
open Sheet

theorem planar_order (hd : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    {x y : Grid 2 d} (hne : x ≠ y) {k : ℕ} (ha : Access x y k) (hc : effort k ≤ β*g^2) :
    0.01105 ≤ distribution 2 d 64 g β (totalPair 64 x * (totalPair 64 y)ᵀ) := by
  have ht := electron_total hd (by decide) he hg hi hne ha hc
  simp only [d_translate hd (by decide) g β hne,sum_const,nsmul_eq_mul,card_univ] at ht
  rw [mul_comm] at ht
  exact le_of_mul_le_mul_left ht (volume_pos 2 d)

theorem plane_box (hd : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : effort (d+1) ≤ β*g^2) {x y : Grid 2 d} (hne : x ≠ y) :
    0.011 < distribution 2 d 64 g β (totalPair 64 x * (totalPair 64 y)ᵀ) :=
  lt_of_lt_of_le (by norm_num) (planar_order hd he hg hi hne (.inl le_rfl) hc)

end Crystal
end Plaquette
