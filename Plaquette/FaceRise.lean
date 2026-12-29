module

public import Plaquette.FaceFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Charge two uniform layers by using the two arcs on every normal line. -/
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


def diff (u v : Cycle d) (f : Profile n d) (t : Crystal.Slice a d) := f (cell a u t) - f (cell a v t)

theorem line_loss (u v : Cycle d) (f : Profile n d) :
    4*(∑ t, diff a u v f t ^ 2) ≤ length d * dir f f := by
  have hv := sum_le_sum (s := univ) fun t _ =>
    Flow.cycle_difference (fun k => f (cell a k t)) u v
  rw [← Finset.mul_sum,← Finset.mul_sum] at hv
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ (length_pos _).le)
  refine le_trans ?_ (single_le_sum (f := fun b => ∑ x, bondAt f f x (step b x))
    (fun _ _ => sum_nonneg (fun _ _ => bond_nonneg _ _ _)) (mem_univ a))
  rw [← Equiv.sum_comp (flat a d).symm,Fintype.sum_prod_type,sum_comm]
  refine le_of_eq (sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_)
  change _ = bondAt f f (cell a z t) (step a (cell a z t))
  rw [along,bondAt,sq]

end
variable (a : Fin 3)

theorem line_work (u v : Cycle d) (f : Profile 3 d)
    (he : lap f = plane a u - plane a v) :
    length d^2 * dir f f = ∑ t, diff a u v f t := by
  have hp := length_pos d
  rw [← lap_apply,he]
  simp only [plane,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
    mul_assoc,← Finset.mul_sum,sum_sheet,diff,show (3:ℕ)-1 = 2 from rfl]
  field_simp

theorem line_power (u v : Cycle d) (f : Profile 3 d)
    (he : lap f = plane a u - plane a v) :
    dir f f ≤ 1/(4 * length d) := by
  have hp := length_pos d
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (diff a u v f)
  simp only [one_mul,one_pow,sum_const,card_univ,count_slices,nsmul_eq_mul,mul_one,
    ← line_work a u v f he,show (3:ℕ)-1 = 2 from rfl] at ht
  rcases (dir_nonneg f).eq_or_lt with hh|hh
  · rw [← hh]; positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < length d^3 * dir f f by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left (line_loss a u v f) (sq_nonneg (length d))]

theorem plane_upper {Q : Profile 3 d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Dominated Q c)
    (u v : Cycle d) : Q (plane a u - plane a v) ≤ c/(4 * length d) := by
  obtain ⟨f,he,_⟩ := poisson (w := plane a u - plane a v)
    (by simp only [Pi.sub_apply,sum_sub_distrib,sum_plane,sub_self])
  rw [← he]
  exact (h f).trans ((mul_le_mul_of_nonneg_left (line_power a u v f he) hc).trans_eq
    (by ring))
end Layer


end Crystal
end Plaquette
