module

public import Plaquette.MolHydroSlide
public import Plaquette.MolHydroSpin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The pressure error per molecular copy tends to zero as the number of copies grows. -/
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

def tax (x : ℝ) := 43 + excess x 728

theorem tax_nn (hx : 0 ≤ a) : 0 ≤ tax a := by
  unfold tax Crown.excess
  linarith [Real.log_nonneg (show 1 ≤ a+1 by linarith)]

theorem tax_slim : Tendsto (fun x => tax x/x) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x:=(43:ℝ))).div_atTop tendsto_id)
  have hu := Crown.shrink_width.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hu
  have hh := ht.add (hu.div_const 40)
  rw [zero_div,add_zero] at hh
  refine hh.congr' ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [width_sq hx,tax,id];ring

variable [Nonempty J]
include hP
omit [DecidableEq O]

theorem price (hg : P.g ≤ cap J) :
    |Real.log (P.singleZ J) - 2*pop J*gain P.jxy σ| ≤ tax (pop J) := by
  have he : 0 ≤ excess (pop J) 728 :=
    (rates_nn J hP.setting.toSaddle).trans (excess_mono J hP.setting.reference.cap)
  have h₁ : (exp (P.gas J)).trace ≤ 3*P.singleZ J :=
    Intra.lower (chair_ok J) (room_size J) hP.matchL hP.setting.inside hP.positive hP.temp
      hP.upper (Intra.use_cubic hP.cutoff hP.positive)
  have h₂ := hP.setting.lower J
  have h₃ := spinning hP
  have h₄ : 1 ≤ (exp (P.gas J)).trace := mass_ge_one J hP.setting hP.accurate.1
  have h₅ : 3 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have h₆ := Real.exp_log (P.singleZ_pos J)
  have ha : 2*pop J*gain P.jxy σ - 40 ≤ 3 + Real.log (P.singleZ J) := by
    rw [← Real.exp_le_exp,Real.exp_add,h₆]
    exact h₂.trans (h₁.trans (mul_le_mul_of_nonneg_right h₅ (P.singleZ_pos J).le))
  have hb : Real.log (P.singleZ J) ≤ 3+(2*pop J*gain P.jxy σ + excess (pop J) 728) := by
    rw [← Real.exp_le_exp,Real.exp_add,h₆]
    refine le_trans ?_ (mul_le_mul h₅ h₃ (by linarith) (Real.exp_pos _).le)
    linarith [idle hP,(le_abs_self _).trans (slide hP hg)]
  unfold tax
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Hydro

end Cellar.Wire
end Mol
end Plaquette
