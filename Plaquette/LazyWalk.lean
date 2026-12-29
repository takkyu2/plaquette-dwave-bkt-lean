module

public import Plaquette.CubeLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! The lazy nearest-neighbor walk preserves lower bounds and contracts the Dirichlet form. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


def relax (f : Profile d) : Profile d := f - (1/12:ℝ) • lap f

theorem dir_step {n : ℕ} (f g h : Grid n d → ℝ) (t : ℝ) :
    dir (f - t • g) h = dir f h - t * dir g h := by
  rw [dir_symm,← lap_apply,dir_symm f,← lap_apply,dir_symm g,← lap_apply]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
    Finset.mul_sum,mul_left_comm t]

theorem lap_step {n : ℕ} (f g : Grid n d → ℝ) (t : ℝ) :
    lap (f - t • g) = lap f - t • lap g := by
  funext i
  exact dir_step _ _ _ _

theorem lap_relax (f : Profile d) : lap (relax f) = relax (lap f) := lap_step _ _ _

theorem relax_zero {f : Profile d} (hz : ∑ i, f i = 0) : ∑ i, relax f i = 0 := by
  simp only [relax,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,hz,
    ← Finset.mul_sum,lap_sum,mul_zero,sub_zero]

theorem bond_floor {f : Profile d} {m : ℝ} (hf : ∀ z, m ≤ f z) (x y z : Cube d) :
    bondAt f (atomAt x) y z ≤ (f x - m) * (atomAt x y + atomAt x z) := by
  have h1 := hf x
  have h2 := hf y
  have h3 := hf z
  unfold bondAt atomAt
  split <;> split <;> subst_vars <;> linarith

theorem relax_floor {f : Profile d} {m : ℝ} (hf : ∀ z, m ≤ f z) (x : Cube d) :
    m ≤ relax f x := by
  have ha (a : Fin 3) :
      (∑ y, bondAt f (atomAt x) y (step a y)) ≤ (f x - m) * 2 := by
    refine le_trans (sum_le_sum (s := univ) (fun y _ => bond_floor hf x y (step a y))) ?_
    rw [← Finset.mul_sum,sum_add_distrib,translate_sum a (atomAt x)]
    simp [atomAt]; exact le_of_eq (by ring)
  rw [relax,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lap,dir,Fin.sum_univ_three]
  linarith only [ha 0,ha 1,ha 2,hf x]

theorem spectral {f : Profile d} (hz : ∑ i, f i = 0) :
    dir f f ≤ (3/8)*length d ^ 2 * product (lap f) (lap f) := by
  have he := sum_mul_sq_le_sq_mul_sq univ (lap f) f
  rw [lap_apply] at he
  simp only [sq] at he
  have hn : 0 ≤ product (lap f) (lap f) := sum_nonneg fun _ _ => mul_self_nonneg _
  rcases (dir_nonneg f).eq_or_lt with h|h
  · rw [← h]; positivity
  · apply le_of_mul_le_mul_right _ h
    exact he.trans ((mul_le_mul_of_nonneg_left (poincare hz) hn).trans_eq (by ring))

theorem relax_step (f : Profile d) :
    dir (relax f) (relax f) ≤ dir f f - product (lap f) (lap f)/12 := by
  have hh : dir f (lap f) = product (lap f) (lap f) := (lap_apply f _).symm
  rw [relax,dir_step,dir_symm f,dir_step,dir_symm (lap f) (_ - _),dir_step,dir_symm (lap f) f,hh]
  linarith only [lap_top (lap f)]

def speed (d : ℕ) := 2/(9 * length d ^ 2)

theorem relax_decay {f : Profile d} (hz : ∑ i, f i = 0) :
    dir (relax f) (relax f) ≤ Real.exp (-speed d) * dir f f := by
  have hp := length_pos d
  have he : speed d * dir f f ≤ product (lap f) (lap f)/12 := by
    rw [speed,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [spectral hz]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-speed d)) (dir_nonneg f)
  linarith only [he,hh,relax_step f]

end Flow

end Crystal
end Plaquette
