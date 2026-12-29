module

public import Plaquette.OpticMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The exact price of orthogonal insertions on one face after time averaging. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

variable {m N : ℕ} {δ g ξ ζ : ℝ}
def face (ξ ζ : ℝ) := ((1-ξ)/2)*((2-ζ)/2)
def metric (δ ξ ζ g : ℝ) := (δ*g*face ξ ζ)⁻¹
def toll (l : Levels) (m N : ℕ) (δ ξ ζ g : ℝ) :=
  4 * (∑ a : Fin m, mult l δ a ^ 2) * metric δ ξ ζ g ^ 2 / N

theorem face_bound (hx : 0 < ξ ∧ ξ ≤ 10^(-60:ℤ)) (hz : 0 < ζ ∧ ζ ≤ 10^(-60:ℤ)) :
    0.4999 ≤ face ξ ζ ∧ face ξ ζ ≤ 1 := by
  have ha := hx.2.trans (by norm_num : (10:ℝ)^(-60:ℤ) ≤ 0.0001)
  have hb := hz.2.trans (by norm_num : (10:ℝ)^(-60:ℤ) ≤ 0.0001)
  rw [face]
  constructor
  · exact (show (0.4999:ℝ) ≤ 0.49995*0.99995 by norm_num).trans
      (mul_le_mul (by linarith only [ha]) (by linarith only [hb]) (by norm_num)
        (by linarith only [ha]))
  exact (mul_le_mul (by linarith only [hx.1] : (1-ξ)/2 ≤ 1)
    (by linarith only [hz.1] : (2-ζ)/2 ≤ 1) (by linarith only [hb]) zero_le_one).trans
    (by norm_num)

theorem strength_price (l : Levels) (hm : Mesh m δ)
    (hx : 0 < ξ ∧ ξ ≤ 10^(-60:ℤ)) (hz : 0 < ζ ∧ ζ ≤ 10^(-60:ℤ)) :
    (rates l).J ≤ 4*1.001*strength l m δ * face ξ ζ ^ 2 := by
  have hf := face_bound hx hz
  have hh := (hm.interval l).1
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hf.1 2)
    (show 0 ≤ strength l m δ by linarith only [hh])
  linarith only [he,hh,(abs_le.mp (hm.close l)).1]

theorem toll_price (l : Levels) (hm : Mesh m δ) (hN : 0 < N) (hg : 0 < g)
    (hx : 0 < ξ ∧ ξ ≤ 10^(-60:ℤ)) (hz : 0 < ζ ∧ ζ ≤ 10^(-60:ℤ)) :
    80*N*(unit m δ*((rates l).J*g^2))*toll l m N δ ξ ζ g ≤ 1.001/4 := by
  have ht := hm.positive l
  have hf : 0 < face ξ ζ := lt_of_lt_of_le (by norm_num) (face_bound hx hz).1
  have hd := hm.fine
  have hn := hm.mpos
  have he := strength_price l hm hx hz
  rw [strength] at he
  rw [unit,length,toll,mult_norm,metric]
  field_simp at he ⊢
  linarith only [he]

theorem normalization (l : Levels) (hm : Mesh m δ) :
    (∑ j : Fin m, ∑ i : Fin m, (if i < j then
      (kernel l m δ i j /(8*total l m δ)) * (16*shape l (sep δ i j)) else 0)) = 1 := by
  have he (i j : Fin m) :
      (if i < j then (kernel l m δ i j /(8*total l m δ)) * (16*shape l (sep δ i j)) else 0) =
      (2/total l m δ) * (if i < j then shape l (sep δ i j)^2 else 0) := by
    split
    · next h => rw [kernel_at _ _ h];ring
    rw [mul_zero]
  have hw := kernel_sq l m δ
  change δ * total l m δ / m = _ at hw
  rw [triangle] at hw
  have hp := hm.positive l
  have hd := hm.fine
  have hn := hm.mpos
  field_simp at hw
  rw [← triangle_sum_fin] at hw
  simp only [he,← mul_sum]
  unfold sep
  field_simp
  linarith only [hw]

end Optic
end Mol
end Plaquette
