module

public import Plaquette.MolHydroCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Schwarz's inequality on a fixed large disk changes the isolated trace by at most one. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

namespace Hydro
variable (hP : Regular P J O δ R σ)

variable [Nonempty J]
include hP
omit [DecidableEq O]

theorem test_cost (hg : P.g ≤ cap J) (x : ℂ) (hx : ‖x‖ ≤ width J) :
    ‖test J P x‖ ≤ flatFee J := by
  have hr : 1 ≤ width J := by unfold width;linarith [flat_pos J]
  have hc : StableHeat (fun _ : Unit => chair J) {()} (lone J P x) (target J Empty) :=
    controlled _ (home J) hP.matchL hP.setting.inside (by norm_num)
      (fun e => nomatch e) hr (fun _ _ => hx) (fun e => nomatch e)
      hP.positive hg hP.temp hP.upper
  refine (complex_trace _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using hc.heat

theorem slide (hg : P.g ≤ cap J) :
    |P.singleZ J - (exp (P.freeCell J)).trace| ≤ 1 := by
  have hr : 1 < width J := by unfold width;linarith [flat_pos J]
  have h := Air.move (S:=Metric.ball (0:ℂ) (width J)) (smooth J P).differentiableOn
    (fun z hz => test_cost hP hg z (by simpa using (Metric.mem_ball.mp hz).le))
    (by linarith : 0 < width J) (Set.Subset.refl _) (y:=1) (by simpa using hr)
  rw [real,free,dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    dist_zero_right,norm_one,mul_one] at h
  exact h.trans ((div_le_iff₀ (by linarith : 0 < width J)).mpr (by unfold width;linarith))

end Hydro

end Cellar.Wire
end Mol
end Plaquette
