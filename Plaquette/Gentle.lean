module

public import Plaquette.Displace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pay the real part of a local field translation with half the atomic allowance. -/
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

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ} {z : Tagged n}


def Gentle (j : ℕ) (X : Label n) (h : ℝ) (ψ : Face n) :=
  ∀ ⦃f p⦄, AtScale X (margin j) (lengthR j) 1 f p → |f ⬝ᵥ ψ| ≤ (h/2)*p

theorem Gentle.smaller (g : Gentle j Y h ψ) (hs : X ⊆ Y) : Gentle j X h ψ :=
  fun _ _ hf => g (hf.mono hs le_rfl le_rfl)

theorem character_size (m : ℤ) (f g ψ : Face n) :
    ‖character ψ (tag m f g)‖ = Real.exp (f ⬝ᵥ ψ) := by
  rw [character,Complex.norm_exp]
  simp [tag,pair_value]

theorem Gentle.pull (g : Gentle j X h ψ) (hh : 0 ≤ h) (H : Guard s (h/2) j X T M) :
    Guard s h j X (fun z => character ψ z*T z) M := by
  refine ⟨(character_regular _).mul H.regular,H.nonneg,?_⟩
  intro z m I η p q a
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (H.le a) (norm_nonneg _)).trans ?_
  rw [a.write,character_size,mul_left_comm,chargeFee,chargeFee,
    mul_left_comm (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (credit_pos ..).le) H.nonneg
  linarith [(abs_le.mp (g a.realPart)).2,mul_nonneg hh a.nonneg.2]

theorem Good.shift (u : Good s h j X P M) (hh : 0 ≤ h) (g : Gentle j X h ψ) :
    Good s (h/2) j X (shiftBy ψ P) M := by
  refine ⟨u.on.diagonal _,u.cost.nonneg,?_⟩
  intro T N H
  rw [shift_act]
  exact u.cost.cost (g.pull hh H)

theorem unit_credit (hj : j ≤ k) (I : Flow n) :
    credit (reg n k) I ≤ credit (reg n j) I := by
  simp only [credit,balance_eq,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (reg_mono hj _) _) (by norm_num)

theorem Good.delay (g : Good s h j X P M) (hj : j ≤ k) :
    Good s h k X P M := by
  refine ⟨g.on.mono (Subset.refl _) (by unfold margin; have := span_mono hj; omega),
    g.cost.nonneg,?_⟩
  intro T N H
  apply g.cost.cost
  refine ⟨H.regular,H.nonneg,?_⟩
  intro z m I η p q a
  exact (H.le (a.next hj)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (unit_credit hj _) (Real.exp_pos _).le) H.nonneg)

end Coarse
end Plaquette
