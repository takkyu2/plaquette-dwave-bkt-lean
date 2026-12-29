module

public import Plaquette.WindSum
public import Plaquette.RayCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The single-slot transform is the transfer gate for the physical Hubbard cut. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {κ : Type}

theorem wave_scale (A : Sq κ) (k r : ℝ) :
    wave (r • A) k = (r*r) • wave A k := by
  funext x
  rw [Pi.smul_apply,wave,wave,smul_kronecker,kronecker_smul,smul_smul,liftR_smul,smul_comm]

theorem wave_cut (d : ℕ) (W : Type) [Fintype W] [DecidableEq W] (g : ℝ) :
    (∑ i : Lines W, g • wave (post d i) (seam i)) =
      cut (order : Row d W → ℕ) g := by
  simp only [Lines,Fintype.sum_prod_type,Fintype.sum_bool,post,bank,modeOp,
    ite_true,Bool.false_eq_true,ite_false,seam,transfer,electron,cut,face,link,neg_zero]
  simp only [sum_add_distrib]
  abel

variable (a : Layers d W P E) (s : Signs W) {g : ℝ} (z : ℝ)
def halfStep (g : ℝ) := (a.piece s g - (z/2) • 1)

theorem wind_gate (hg : 0 ≤ g) {w : α → ℝ} (hw : ∀ u, 0 ≤ w u) (u : α)
    {r : ℝ} (hr : 0 ≤ r) :
    atom ((wall a s g z w).dilute r) seam u =
      gate (halfStep a s z g) (cut order g) (r*w u) := by
  have he (i : Lines W) :
      wave (((wall a s g z w).dilute r).pass u i) (seam i) =
        (r*w u) • (g • wave (post d i) (seam i)) := by
    change wave (Real.sqrt r • Real.sqrt (w u*g) • post d i) _ = _
    rw [wave_scale,wave_scale,Real.mul_self_sqrt hr,Real.mul_self_sqrt (mul_nonneg (hw u) hg),
      smul_smul,smul_smul,mul_assoc]
  rw [atom,gate,← wave_cut]
  simp only [he,← Finset.smul_sum]
  change wave (1 + r • w u • halfStep a s z g) 0 + _ = _
  rw [smul_smul]

end Phase

end Surface
end Plaquette
