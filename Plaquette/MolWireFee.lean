module

public import Plaquette.MolWireSix
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Coefficient cost at fixed strip width, independent of the number of plaquettes per vertex. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

def sixFee := (2000:ℝ) * Real.exp 4

theorem sixFee_pos : 0 < sixFee := by unfold sixFee; positivity

theorem strip_two (hz : |z.re| ≤ 2) :
    ‖Complex.exp (2*z)‖ ≤ Real.exp 4 ∧ ‖Complex.exp (-(2*z))‖ ≤ Real.exp 4 := by
  simp only [Complex.norm_exp,Real.exp_le_exp,Complex.neg_re,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  constructor <;> linarith [abs_le.mp hz]

theorem charge_limit (l : Levels) (o : Bool) (hγ : |γ| ≤ 201/500)
    (hz : |z.re| ≤ 2) (c : Fin 6) : ‖chargePrice l o γ z c‖ ≤ sixFee := by
  obtain ⟨hj,hq⟩ := channel_cost l o
  have hc := offset_cost l o
  have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)
  have hh : |- (Zw l o*γ^2 + 2*(0:ℝ)*γ)| ≤ 1206 := by
    rw [show - (Zw l o*γ^2 + 2*(0:ℝ)*γ) =
      offset l o - outside l o γ by unfold outside; ring]
    exact (abs_sub ..).trans ((add_le_add hc (adjust_cost l o hγ)).trans (by norm_num))
  have hn : ‖- ((Zw l o:ℂ)*γ^2 + 2*(0:ℝ)*γ)‖ ≤ 1206 := by
    simpa using (show ‖((- (Zw l o*γ^2 + 2*(0:ℝ)*γ) : ℝ):ℂ)‖ ≤ 1206 from
      (Complex.norm_real _).trans_le ((Real.norm_eq_abs _).trans_le hh))
  have hw (u : ℂ) (hu : ‖u‖ ≤ Real.exp 4) : ‖-((Jw l o:ℂ)/2)*u‖ ≤ sixFee := by
    rw [sixFee,norm_mul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat]
    exact mul_le_mul (by linarith) hu (norm_nonneg u) (by norm_num)
  have hy : 1206 ≤ sixFee := by unfold sixFee; linarith
  fin_cases c
  · exact hn.trans hy
  · change ‖(Zw l o:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  · change ‖((0:ℝ):ℂ)‖ ≤ _
    simpa using sixFee_pos.le
  · change ‖((0:ℝ):ℂ)‖ ≤ _
    simpa using sixFee_pos.le
  · exact hw _ (strip_two hz).1
  exact hw _ (strip_two hz).2

end Wire

end Cellar
end Mol
end Plaquette
