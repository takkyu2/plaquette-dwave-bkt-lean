module

public import Plaquette.SquareBound
public import Plaquette.SquareStatic
public import Plaquette.SquareWindow
public import Plaquette.CubicStiffness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform curvature without an upper bound on the inverse temperature. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

open Flow (length length_pos)
open Crystal.Layer

theorem length_large (hd : 10^25 ≤ d) : 10^25 ≤ length d := by
  have h : (10:ℝ)^25 ≤ d := by exact_mod_cast hd
  unfold length
  linarith only [h]

theorem unit_cost (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) : 1*g^2 ≤ 1 := by
  have h := hi.trans (show (10:ℝ)^(-18:ℤ) ≤ 1 by norm_num)
  nlinarith only [h,hg]

theorem mean_size {w : ℝ} (h : Tide.Budget n d 1 g β R m w) :
    m*g^2 ≤ volume n d / 10^12 := by
  linarith only [h.atMost,volume_pos n d]

theorem plane_bound (hl : 10^25 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (ht : Sheet.effort (d+1) ≤ β*g^2)
    (a : Fin 2) (b : Cycle d) :
    1/10^44*g^2 ≤ Mirror.response β (Crystal.Z (squares 64 tuned g) g β a b) := by
  have hL := length_large hl
  by_cases hs : 10^28 ≤ β*g^2
  · obtain ⟨R,m,w,h⟩ := Tide.schedule (n:=2) le_rfl hl hb hs zero_lt_one (unit_cost hg hi)
    have hd : 0 < d := by omega
    have hn : 64 + 2*2 ≤ 70 := by decide
    have hq := Sheet.short_mean hd hn he hg hi hb ht (mean_size h) h.many
      (by simpa using h.interior)
    simpa using bound hd hn he hg hb le_rfl h
      ((by norm_num : (0.0007:ℝ) ≤ 0.029).trans hq) a b
  · obtain ⟨m,hm,hfit,hx,hs'⟩ := square_window hg hi ((log_large hl).trans ht)
    have hv : m*g^2 ≤ volume 2 d / 10^12 := by
      rw [volume_count]
      linarith only [hs,pow_le_pow_left₀ (by norm_num) hL 2,
        mul_le_mul_of_nonneg_right hfit (sq_nonneg g),sq_nonneg g]
    have hd : 0 < d := by omega
    have hn : 64 + 2*2 ≤ 70 := by decide
    exact dense_bound hd hn he hg (by linarith only [hfit]) hb hs' hx
      (Sheet.short_mean hd hn he hg hi hb ht hv hm hfit) a b

theorem space_bound (hl : 10^25 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) (a : Fin 3) (b : Cycle d) :
    1/10^44*g^2*length d ≤ Mirror.response β (Crystal.Z (squares 64 tuned g) g β a b) := by
  have hL := length_large hl
  by_cases hs : 10^28 ≤ β*g^2
  · obtain ⟨R,m,w,h⟩ := Tide.schedule (n:=3) (by decide) hl hb hs zero_lt_one (unit_cost hg hi)
    have hd : 0 < d := by omega
    have hn : 64 + 2*3 ≤ 70 := by decide
    have hq := Layer.short_mean hd hn (by omega) he hg hi hb hc (mean_size h) h.many
      (by simpa using h.interior)
    have heq : Layer.meanWeight d = fun _ => (volume 3 d)⁻¹ := by
      rw [volume_count]; rfl
    rw [heq] at hq
    simpa using bound hd hn he hg hb (by decide) h
      ((by norm_num : (0.0007:ℝ) ≤ 0.0289).trans hq) a b
  · have hv : β*g^2 ≤ 0.001*volume 3 d := by
      rw [volume_count]
      linarith only [hs,pow_le_pow_left₀ (by norm_num) hL 3]
    rw [mul_comm,← le_inv_mul_iff₀ (length_pos d)]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/10^44 ≤ 10^(-8:ℤ))
      (sq_nonneg _)).trans (twist_floor he (by linarith only [hL]) hg hi hb hc hv a b).le

end SquareBlock
end Surface
end Plaquette
