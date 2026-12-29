module

public import Plaquette.MolBicolor
public import Plaquette.MolPaintedBound
public import Plaquette.MolRigInner
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Bounds on the entire hopping touching one molecular cell, without discarding any spin or orbital. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire
open Molecule (viaF M)
variable {P : Tuning} {c : ℝ} {x y : Site n}


abbrev LocalLink (r m : ℕ) := (Bead r × Molecule.Channel m) ⊕ (Bool × Fin r × Molecule.Channel m)

structure Cheap (P : Tuning) (r m : ℕ) (c : ℝ) : Prop where
  matchL : Matches P.l P.U P.d
  enough : 2 ≤ r
  fixed : Fixed P r m c
  lam : |P.lam| ≤ 2
  gamma : |P.γ| ≤ 201/500
  pos : 0 ≤ P.g
  small : P.g ≤ 1

def out (m : ℕ) : ℝ := 128*(M m)^2
def inner (r m : ℕ) : ℝ := 4 * Fintype.card (LocalLink r m) + 560 * Fintype.card (Face r m)
def size (r m : ℕ) := inner r m + 4 * out m

theorem out_nn (m : ℕ) : 0 ≤ out m := by unfold out; positivity
theorem size_nn (r m : ℕ) : 0 ≤ size r m := by unfold size inner out; positivity

theorem via_cost (t : ℝ) (v w : Bead r) (a : Molecule.Channel m) :
    |(viaF t v w a).2.2| = |t| / 2 := by
  simp [viaF,abs_mul,abs_div,Molecule.pm_abs]

theorem chemical_cost (l : Levels) (h : |γ| ≤ 201/500) : |bias l γ| ≤ 40 := by
  have hj := (rates l).scale
  have hv := (rates l).length
  have hj' : |(rates l).J| ≤ 70 := by rw [abs_le]; constructor <;> linarith
  have hv' : |1+(rates l).v| ≤ 9/4 := by rw [abs_le]; constructor <;> linarith
  rw [bias,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hj' hv' (abs_nonneg _) (by norm_num)) h (abs_nonneg _)
      (by norm_num)) (by norm_num)).trans (by norm_num)

namespace Cheap
variable (h : Cheap P r m c)
include h

theorem across : |Molecule.between r m P.g c| ≤ 2*P.g := by
  rw [show Molecule.between r m P.g c = _ from h.fixed,abs_mul,abs_mul,abs_of_nonneg h.pos,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul h.lam (Intra.unit_cost _) (abs_nonneg _)
    (by norm_num)).trans_eq (mul_one _)) h.pos

theorem weight (p : LocalLink r m) :
    |(Molecule.inside P.d P.l.t P.g c (.inr p)).2.2| ≤ P.g := by
  have hp := h.pos
  rcases p with ⟨v,a⟩|⟨b,i,a⟩ <;> rw [Molecule.inside,via_cost]
  · split
    · rw [weak_unit,abs_mul,abs_of_nonneg hp]
      linarith [mul_le_mul_of_nonneg_left (Intra.unit_cost (Label m)) hp]
    · simp [hp]
  linarith [h.across]

theorem links_bound (x : Site n) : Bound (linksInside P r m c x)
    (P.g*(4 * Fintype.card (LocalLink r m))) := by
  refine (Bound.sum_const (r:=4*P.g) (f:=fun p : LocalLink r m =>
    both (move x x (Molecule.inside P.d P.l.t P.g c (.inr p)))) fun p => ?_).mono
      (le_of_eq (by ring))
  have ht := move_bound x x (Molecule.inside P.d P.l.t P.g c (.inr p))
  exact (ht.add ht.transpose).mono (by linarith [h.weight p])

theorem axis_bound (e : Bond n) (i : Bool) (t : ℝ) :
    Bound (Flux.axis (hub P r m c) i t e) (P.g * out m) := by
  have he := transfer_bound (hub P r m c) e
  have hb := ((Amplify.grand _).bound he).dbl_norm
      (mul_nonneg (by norm_num) (budget_nonneg _))
      (Complex.exp (Flux.angle (Flux.weight i e) t))
  have hz : ‖Complex.exp (Flux.angle (Flux.weight i e) t)‖ = 1 := by
    rw [Flux.angle,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [hz] at hb
  refine (hb.add hb.transpose).mono ?_
  rw [hub,Molecule.budget_eq,out]
  linarith [mul_le_mul_of_nonneg_left h.across (sq_nonneg (M m))]

end Cheap

end Seam
end Mol
end Plaquette
