module

public import Plaquette.RiserFock
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real part of an arbitrary polydisc deformation has a volume-independent rate for both charge shifts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {S I E : Type} [Fintype S] [DecidableEq S] [Fintype I] [Fintype E]
  {n : ℕ} (c : Cell S I E) (β : ℝ) (w : Bond n → ℂ)

def rateAt := |β| * (innerRate c + 32768 * outerRate c)
def full :=
  (↑(-β):ℂ) • ((∑ x : Site n, liftR (onsite c x)) +
    ∑ e, (w e • liftR (transfer c e) + star (w e) • liftR (transfer c e)ᵀ))

theorem full_herm : (full c β w).IsHermitian := by
  have ht : ∀ x : Site n, (onsite c x).IsSymm := fun _ =>
    IsSymm.add (symm_sum _ _ (fun _ => siteTerm_symm _ _ _ _))
      (symm_sum _ _ (fun _ => both_symm _))
  have he (x : Site n) : (liftR (onsite c x))ᴴ = liftR (onsite c x) :=
    (real_adjoint _).trans (congrArg _ (ht x).eq)
  simp only [IsHermitian,full,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_add,conjTranspose_sum,he,real_adjoint,transpose_transpose,starRingEnd_self_apply]
  exact congrArg (_ • ·) (congrArg (_+·) (sum_congr rfl fun _ _ => add_comm ..))

theorem full_still (j : ℤ) : Commute (pane _ j) (full c β w) := by
  refine Commute.smul_right (Commute.add_right (Commute.sum_right _ _ _ ?_)
    (Commute.sum_right _ _ _ ?_)) _
  · intro i _
    exact pane_commute (onsite_shift c (fun _ => 1) i) j
  intro e _
  have h : Shift (charge fun _ => 1) (transfer c e) 0 := by
    have ha := transfer_shift c (fun _ => 1) e
    rw [sub_self] at ha
    exact ha
  exact ((pane_commute h j).smul_right _).add_right
    ((pane_commute (by simpa only [neg_zero] using h.transpose) j).smul_right _)

omit [Fintype I] in
theorem at_rows (hw : ∀ e, ‖w e‖ ≤ 1) :
    Load basic (∑ e, (w e • liftR (transfer c e) + star (w e) • liftR (transfer c e)ᵀ)) (outerRate c) := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine load_sum fun a _ => ?_
  have hi : Function.Injective (fun x : Site n => tip (x,a)) := fun _ _ he => add_right_cancel he
  simp only [transfer,transpose_sum,move_conj,liftR_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  rw [sum_comm]
  refine load_sum fun i _ => ?_
  rw [Finset.sum_add_distrib]
  exact (row (c.outer a i) Function.injective_id hi (w:=fun x => w (x,a))
    (fun _ => hw _)).add
      (row (invert (c.outer a i)) hi Function.injective_id (w:=fun x => star (w (x,a)))
        (fun _ => by rw [norm_star];exact hw _))

theorem accelerate (hw : ∀ e, ‖w e‖ ≤ 32768) : Fast (full c β w) basic (rateAt c β) := by
  let v (e : Bond n) := w e / 32768
  have hm (e) : ‖v e‖ ≤ 1 := by
    unfold v
    rw [norm_div]
    norm_num
    linarith [hw e]
  have hv := (at_rows c v hm).real 32768
  have ht (e) : ((↑(32768:ℝ)):ℂ) * v e = w e := by
    unfold v
    push_cast
    field_simp
  have hu (e) : ((↑(32768:ℝ)):ℂ) * star (v e) = star (w e) := by
    simpa [mul_comm] using congrArg star (ht e)
  rw [Finset.smul_sum,abs_of_pos (by norm_num : (0:ℝ)<32768)] at hv
  simp only [smul_add,smul_smul,ht,hu] at hv
  have h : Load basic (full c β w) (rateAt c β) := by
    rw [rateAt,← abs_neg β]
    exact ((at_cells c n).add hv).real _
  exact ⟨basics _,full_herm ..,h.nn,h.speed,h.rate⟩

end Ladder
end Charge
end Plaquette
