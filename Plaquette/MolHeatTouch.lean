module

public import Plaquette.MolHeatExpose
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! First-order endpoint cost is the product of the local perturbation amplitude and a quadratic thermal price. -/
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


def meter (r m : ℕ) (β s : ℝ) :=
  ((Fintype.card (Face r m):ℝ)+1) * debt β s

theorem meter_nn (r m : ℕ) (hb : 0 ≤ β) (s : ℝ) : 0 ≤ meter r m β s :=
  mul_nonneg (by positivity) (debt_nn hb _)

variable {G Y : Sq (Labels n r m)} [Nonempty (Labels n r m)]

theorem Exposed.touch (he : Exposed P m r G) (hl : Matches P.l P.U P.d) (hp : 0 ≤ P.g)
    (hh : G.IsSymm) (hβ : 0 ≤ β) {e : Bond n} {t : ℝ}
    (hw : Incident e Y (t * (P.g*(enlarged m/2)))) (ht : 0 ≤ t) :
    -β * Gibbs.avg ((-β) • G) Y ≤ t * meter r m β (P.g*reachCost r m) := by
  let s := P.g * reachCost r m
  let E : Sq (Labels n r m) := oddAt pbit e.1
  have hq : Projection E := event_proj _
  have hs := hh.smul (-β)
  have hn : 0 ≤ s := mul_nonneg hp (reach_nn _ _)
  have hy : Bound Y (t*s) :=
    hw.cost.mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith [enlarged_nn m,enlarged_le r m]) hp) ht)
  have ha := Gibbs.active_bound hs hq hy (mul_nonneg ht hn) hw.flip
  have hg := Gibbs.absorb (show 0 < Mol.gap by norm_num [Mol.gap]) s
    (Gibbs.positive hs hq.nonneg)
  have hd : Mol.gap * Gibbs.avg ((-β) • G) E ≤
      Gibbs.avg ((-β) • G) ((2:ℝ) • paycell r m P.l P.U P.d e.1) := by
    rw [← smul_eq_mul,← map_smul]
    refine Gibbs.mono hs fun x => ?_
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,smul_mulVec,dotProduct_smul,smul_eq_mul]
    unfold E
    linarith only [cell_dominates (r:=r) (m:=m) hl e.1 x]
  have hi := (mul_le_mul_of_nonneg_left hd hβ).trans (he.local_bound hl hp hh hβ e.1)
  let q := Gibbs.avg ((-β) • G) E
  have h₁ : β * (2*s*Real.sqrt q) ≤ meter r m β s := by
    have h₂ := mul_le_mul_of_nonneg_left hg hβ
    have h₃ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Face r m))) (debt_nn hβ s)
    change β * (Mol.gap * q) ≤ Fintype.card (Face r m) * debt β s at hi
    unfold meter
    rw [add_mul,one_mul]
    have h₄ : 4*β*s^2/Mol.gap ≤ debt β s := by
      unfold debt
      refine le_add_of_le_of_nonneg (div_le_div_of_nonneg_right ?_ (by norm_num [Mol.gap]))
        (by positivity)
      linarith only [mul_nonneg hβ (sq_nonneg s)]
    simp only [div_eq_mul_inv _ Mol.gap] at h₂ h₄
    unfold q at *
    linarith only [hi,h₂,h₃,h₄]
  have h₂ := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) ha) hβ
  change _ ≤ t * meter r m β s
  unfold q at h₁
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ ht]

end Seam
end Mol
end Plaquette
