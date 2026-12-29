module

public import Plaquette.WireSix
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

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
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

theorem charge_limit (hl : Matches l U d) (hγ : |γ| ≤ 201/500)
    (hz : |z.re| ≤ 2) (c : Fin 6) : ‖chargePrice l U d γ z c‖ ≤ sixFee := by
  obtain ⟨hj,hq,hf,hc⟩ := square_ranges hl
  have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)
  have hh : |- (anis l U d*γ^2 + 2*Local.bias l U d*γ)| ≤ 1206 := by
    rw [show - (anis l U d*γ^2 + 2*Local.bias l U d*γ) =
      Local.constant l U d - outside l U d γ by unfold outside; ring]
    exact (abs_sub ..).trans ((add_le_add hc (adjust_cost hl hγ).2).trans (by norm_num))
  have hn : ‖- ((anis l U d:ℂ)*γ^2 + 2*Local.bias l U d*γ)‖ ≤ 1206 := by
    simpa using (show ‖((- (anis l U d*γ^2 + 2*Local.bias l U d*γ) : ℝ):ℂ)‖ ≤ 1206 from
      (Complex.norm_real _).trans_le ((Real.norm_eq_abs _).trans_le hh))
  have hw (u : ℂ) (hu : ‖u‖ ≤ Real.exp 4) : ‖-((Local.J l U d:ℂ)/2)*u‖ ≤ sixFee := by
    rw [sixFee,norm_mul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat]
    exact mul_le_mul (by linarith) hu (norm_nonneg u) (by norm_num)
  have hy : 1206 ≤ sixFee := by unfold sixFee; linarith
  fin_cases c
  · exact hn.trans hy
  · change ‖(anis l U d:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  · change ‖(Local.bias l U d:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  · change ‖(Local.bias l U d:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  · exact hw _ (strip_two hz).1
  exact hw _ (strip_two hz).2

end Wire

end Cellar
end Plaquette
