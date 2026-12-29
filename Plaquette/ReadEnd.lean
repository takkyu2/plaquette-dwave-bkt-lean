module

public import Plaquette.ReadGas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The empty family dominates once the last local size times the number of remaining squares is small. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


theorem Rates.reduce (g : Rates s h j r F q M) (hr : 1 ≤ r) :
    LocalSum j (labels n j) id q M :=
  g.pay.lower (fun X hx => (g.good X hx).cost.nonneg)
    (fun X hx => le_mul_of_one_le_left (g.good X hx).cost.nonneg (charge_one _ X hr))

theorem Sized.final (a : Sized s h j r F M) (hh : 0 ≤ h) (hr : 1 ≤ r)
    (hj : spanR j ≤ side n) (he : (side n:ℝ)^2*M ≤ lengthR j^2*N) (hn : N ≤ 1) :
    ‖read j F-1‖ ≤ 2*N := by
  obtain ⟨q,g⟩ := a
  have h₁ := (g.reduce hr).total hj (fun X hx => (mem_labels.mp hx).1)
  have h₂ : ∑ X ∈ labels n j, q X ≤ N :=
    le_of_mul_le_mul_left (h₁.trans he) (pow_pos (lengthR_pos _) _)
  have hp := sum_nonneg (s:=labels n j) (f:=q) fun X hx => (g.good X hx).cost.nonneg
  have hv := Real.abs_exp_sub_one_le ((abs_of_nonneg hp).le.trans (h₂.trans hn))
  rw [abs_of_nonneg hp] at hv
  exact (g.error_le hh).trans ((le_abs_self _).trans
    (hv.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))))

theorem State.Live.raw {v : State n} (g : v.Live s h j r M) (hh : 0 ≤ h)
    (hu : h ≤ 1) (hj : spanR j ≤ side n) :
    Sized s h j r (v.raw j) (M + multiplierCost*|v.t|) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  exact g.good.add (stripe_rates s r hh hu hj
    (g.ready.imp_left fun he => by rw [he,Complex.ofReal_zero])).sized

end Coarse
end Plaquette
