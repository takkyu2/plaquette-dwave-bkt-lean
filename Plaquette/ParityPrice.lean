module

public import Plaquette.TotalBit
public import Plaquette.ColorLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The odd-cell event is covered by individual plaquette excitations; the reserve is a sum of bare plaquette energies. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}

def seat (l : Local.Levels) (U d : ℝ) (v : Site n) (z : Face r m) :=
  retain (place v z) (doubled n r m) l U d

def paycell (r m : ℕ) (l : Local.Levels) (U d : ℝ) (v : Site n) :=
  ∑ z : Face r m, seat l U d v z

theorem ambient_odd (v : Site n) (z : Face r m) :
    Local.ambient (place v z) (doubled n r m) localOdd =
      event (fun i : Labels n r m => oddBit (tally (place v z) i.1.val)) := by
  rw [Local.ambient,AlgHom.comp_apply,doubled_op,localOdd_eq]
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [event,dbl,block]
  have h : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  simp [event,dbl,block,diagonal_apply_ne _ h,diagonal_apply_ne _ (show (i,b) ≠ (j,c)
    from fun he => hij (congrArg Prod.fst he))]

theorem subprojection {κ : Type} [Fintype κ] [DecidableEq κ] {P Q : Sq κ}
    (hp : Projection P) (hq : Projection Q) (he : P * Q = P) (x : κ → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  have hh := hp.le (Q *ᵥ x)
  rw [← hp.square,gram_quad,mulVec_mulVec,he,← gram_quad,hp.square,← gram_quad,hq.square] at hh
  exact hh

theorem face_dominates (h : Local.Matches l U d) (v : Site n) (z : Face r m)
    (x : Labels n r m → ℝ) :
    Local.gap/2 * (x ⬝ᵥ (event (fun i : Labels n r m =>
      oddBit (tally (place v z) i.1.val)) *ᵥ x)) ≤ x ⬝ᵥ (seat l U d v z *ᵥ x) := by
  have ht := event_proj (fun i : Labels n r m => oddBit (tally (place v z) i.1.val))
  rw [← ambient_odd] at ht ⊢
  refine le_trans ?_ (retain_gap (place v z) (doubled n r m) h x)
  exact mul_le_mul_of_nonneg_left (subprojection ht (Local.ambient_high _ _ l)
    (by rw [← map_mul,odd_high]) x) (by norm_num [Local.gap])

theorem cell_dominates (h : Local.Matches l U d) (v : Site n) (x : Labels n r m → ℝ) :
    Local.gap/2 * (x ⬝ᵥ (oddAt pbit v *ᵥ x)) ≤ x ⬝ᵥ (paycell r m l U d v *ᵥ x) := by
  rw [paycell,sum_mulVec,dotProduct_sum]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun z _ => face_dominates h v z x)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [Local.gap])
  simp only [oddAt,event_sum]
  rw [sum_comm (s:=(univ:Finset (Face r m)))]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (oddbit_total _) (sq_nonneg _)

end Odd
end Plaquette
