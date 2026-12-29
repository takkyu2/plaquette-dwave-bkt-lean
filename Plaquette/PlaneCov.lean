module

public import Plaquette.FaceFloor
public import Plaquette.FaceRise
public import Plaquette.CrossClock
public import Plaquette.OnePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Equal layer responses and complementary off-diagonal bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


open Flow (length length_pos length_card)
section
variable (a : Fin n)


variable {Q : Profile n d → ℝ} (h : Reflections Q)
include h

theorem same_plane (u v : Cycle d) : Q (plane a u) = Q (plane a v) := by
  have hs (z : Cycle d) : Q (plane a (z+1)) = Q (plane a z) := by
    have ht := h.turn _ _ _ _ (plane_step a (z+1) 0).exchange
    rw [in_front,add_right_cancel (behind (z+1))] at ht
    exact ht
  have he (k : ℕ) : Q (plane a (u+k)) = Q (plane a u) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,← add_assoc,hs,ih]
  simpa using (he (v-u).val).symm

theorem plane_cov (u v z : Cycle d) :
    cov Q (plane a u) (plane a v) = Q (plane a z) - Q (plane a u - plane a v) / 2 := by
  rw [h.minus,same_plane a h u z,same_plane a h v z]
  ring

theorem cov_diff (u v s t : Cycle d) :
    cov Q (plane a u - plane a v) (plane a s - plane a t) =
      cov Q (plane a u) (plane a s) + cov Q (plane a v) (plane a t) -
      cov Q (plane a u) (plane a t) - cov Q (plane a v) (plane a s) := by
  have he (f v w : Profile n d) : cov Q (f-v) w = cov Q f w - cov Q v w := by
    rw [eq_sub_iff_add_eq,← h.add,sub_add_cancel]
  rw [he,h.symm _ (plane a s - plane a t),h.symm (plane a v),he,he,
    h.symm (plane a s),h.symm (plane a t),h.symm (plane a s),h.symm (plane a t)]
  ring

end
variable (a : Fin 3) {Q : Profile 3 d → ℝ} (h : Reflections Q)
include h

theorem plane_relative {r : ℝ} (h₀ : ∀ x y, -r ≤ Q (atomAt x - atomAt y)) (z : Cycle d) :
    Q (meanWeight d) ≤ Q (plane a z) + r/(2*length d^2) := by
  rw [← plane_average a,h.smul,h.all]
  have hb (u v : Cycle d) :
      cov Q (plane a u) (plane a v) ≤ Q (plane a z) + r/(2*length d^2) := by
    rw [plane_cov a h u v z,show r/(2*length d^2) = r/length d^2/2 by ring]
    have hf := plane_lower a h h₀ u v
    rw [neg_div] at hf
    linarith only [hf]
  have ht := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => hb u v
  refine le_trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,length_card]
  have hL := length_pos d
  exact le_of_eq (by field_simp)

theorem gap_cov {r c : ℝ} (h₀ : ∀ x y, -r ≤ Q (atomAt x - atomAt y))
    (hc : 0 ≤ c) (hir : Dominated Q c) (u v s t : Cycle d) :
    cov Q (plane a u - plane a v) (plane a s - plane a t) ≤ c/(4*length d)+r/length d^2 := by
  rw [cov_diff a h,plane_cov a h u s u,plane_cov a h v t u,
    plane_cov a h u t u,plane_cov a h v s u]
  have h₁ := plane_lower a h h₀ u s
  have h₂ := plane_lower a h h₀ v t
  rw [neg_div] at h₁ h₂
  linarith only [h₁,h₂,plane_upper a hc hir u t,plane_upper a hc hir v s]

omit h in
theorem point_price (hd : 0 < d) (hn : 64 + 2*n ≤ 70)
    {g β : ℝ} {N : ℕ} (hg : 0 ≤ g) (hβ : 80*N ≤ β) (hN : 0 < N) (x y : Grid n d) :
    -(440000/(N:ℝ)) ≤ responseQ hd hn g β N (atomAt x - atomAt y) := by
  rw [combined_form]
  apply Net.clock_price _ hg hβ hN
  rw [mass_square (by decide)]
  exact mass_sub_points _ _

end Layer


end Crystal
end Plaquette
