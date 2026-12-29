module

public import Plaquette.WatchFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Uniform layer differences in two and three dimensions with the correct length scaling. -/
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


open Crystal.Layer
open Flow (length_pos)

def width (n d : ℕ) := Flow.length d^(n-2)
theorem width_pos (n d : ℕ) : 0 < width n d := pow_pos (length_pos d) _
theorem width_one (n d : ℕ) : 1 ≤ width n d :=
  one_le_pow₀ (by unfold Flow.length; linarith [Nat.cast_nonneg (α:=ℝ) d])
theorem width_step (hn : 2 ≤ n) (d : ℕ) :
    Flow.length d ^ (n-1) = width n d * Flow.length d := by
  rw [show n-1=n-2+1 by omega,pow_succ,width]

variable {P : Layer.Profile n d → ℝ} {r : ℝ} (a : Fin n) (hn : 2 ≤ n) (hu : n ≤ 3)
include hn hu

theorem drop_upper (hr : 0 ≤ r) (h : Dominated P r) (u v : Cycle d) :
    P (plane a u - plane a v) ≤ r/width n d := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · simpa [width] using (strip_upper a hr h u v).trans (by linarith : r/4 ≤ r)
  rw [width,show (3:ℕ)-2=1 from rfl,pow_one]
  exact (plane_upper a hr h u v).trans (div_le_div_of_nonneg_left hr (length_pos _)
    (by linarith only [length_pos d]))

theorem drop_lower (hr : 0 ≤ r) (hf : Reflections P)
    (hp : ∀ v, Time.mass v ≤ 2 → -r ≤ P v) (u v : Cycle d) :
    -(r/width n d) ≤ P (plane a u - plane a v) := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · rw [width,show (2:ℕ)-2=0 from rfl,pow_zero,div_one]
    refine hp _ ((sum_le_sum (fun z _ => abs_sub (plane a u z) (plane a v z))).trans ?_)
    rw [sum_add_distrib]
    change Time.mass (plane a u) + Time.mass (plane a v) ≤ _
    norm_num [plane_mass]
  have he := plane_lower a hf (fun x y => hp _ (mass_sub_points x y)) u v
  rw [neg_div] at he
  rw [width,show (3:ℕ)-2=1 from rfl,pow_one]
  have hl : 1 ≤ Flow.length d := by unfold Flow.length; linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact le_trans (neg_le_neg (div_le_div_of_nonneg_left hr (length_pos d)
    (by nlinarith only [hl]))) he

theorem all_layers : (Flow.length d)⁻¹ • (∑ u : Cycle d, plane a u) = spread n d := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
  · exact strip_average a d
  rw [plane_average]
  funext x
  change (Flow.length d ^ 3)⁻¹ = (volume 3 d)⁻¹
  rw [volume_count]

theorem relative (h : Reflections P) (h₀ : ∀ i j, -r ≤ P (plane a i - plane a j))
    (z : Cycle d) : P (spread n d) ≤ P (plane a z) + r/2 := by
  rw [← all_layers a hn hu,h.smul,h.all]
  have hb (u v : Cycle d) : cov P (plane a u) (plane a v) ≤ P (plane a z) + r/2 := by
    rw [plane_cov a h u v z]
    linarith only [h₀ u v]
  have ht := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => hb u v
  refine le_trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Flow.length_card]
  have hL := length_pos d
  exact le_of_eq (by field_simp)

end Fold


end Dimer
end Mol
end Plaquette
