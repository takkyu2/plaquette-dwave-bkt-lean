module

public import Plaquette.Ration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Assemble the majorant for the biased packet and the shifted offers. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}
variable {ρ : ℝ} {q w : Label n → ℝ}
    (c : Setup n s h j k b r ρ) (g : Rates s h j r v.F q M)
    (hd : v.t = 0 ∨ dial j ≤ 1) (a : D.CanLift s h j)
    (u : Rates s (h/2) j r G w N)

include c g hd u

theorem Setup.tilted_payment :
    Rates s (h/2) j r G (uniformBill h (totalFee j v.t q) w)
      (chargeUp h * (globalFee M v.t + N)) := by
  have hn := c.reference_fee g hd
  refine ⟨fun X hx => (u.good X hx).mono ?_,?_⟩
  · have hp := (hn.good X hx).cost.nonneg
    refine (le_add_of_nonneg_left hp).trans
      (le_mul_of_one_le_left (add_nonneg hp (u.good X hx).cost.nonneg) ?_)
    linarith [chargeUp_le h]
  have hh := (hn.pay.add u.pay).scale (chargeUp_pos h).le
  convert hh using 1
  funext X
  simp only [paidRate,uniformBill,Pi.add_apply]
  ring

include a

theorem Setup.tilted_grant :
    Grant s (h/2) j k (D.tilted s h j k v G) (uniformBill h (totalFee j v.t q) w)
      (quota (uniformBill h (totalFee j v.t q) w)) := by
  have hn := c.reference_fee g hd
  refine ⟨(c.tilted_payment g hd u).good,fun _ hx => c.tilted_left g hd a u hx,
    fun X hx => (c.tilted_fee g hd u D hx).trans ?_, fun X hx o ho =>
      (c.shift_alloc g hd a hx ho G).mono ?_⟩
  · exact le_mul_of_one_le_left
      (add_nonneg (hn.good X hx).cost.nonneg (u.good X hx).cost.nonneg) (by linarith [chargeUp_le h])
  unfold quota uniformBill chargeUp
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith [(hn.good X hx).cost.nonneg,(u.good X hx).cost.nonneg,
    mul_nonneg (zero_le_one.trans (alloc_one h)) (u.good X hx).cost.nonneg]

end Coarse
end Plaquette
