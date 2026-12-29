module

public import Plaquette.Loam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A Lipschitz estimate for charged translations without any cutoff on the frequencies. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


theorem exp_bound (z : ℂ) :
    ‖Complex.exp z-1‖ ≤ 2*‖z‖*Real.exp ‖z‖ := by
  have ho := Real.one_le_exp_iff.mpr (norm_nonneg z)
  rcases le_total ‖z‖ 1 with he|he
  · exact (Complex.norm_exp_sub_one_le he).trans (le_mul_of_one_le_right (by positivity) ho)
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,Complex.norm_exp]
  have hr := Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  linarith only [hr,ho,mul_le_mul_of_nonneg_right he (Real.exp_pos ‖z‖).le]

theorem exp_tiny {z : ℂ} (he : 0 ≤ ε) (hu : ε ≤ 1) (ht : 0 ≤ t)
    (hz : ‖z‖ ≤ ε*t/4) : ‖Complex.exp z-1‖ ≤ ε*Real.exp t := by
  have hl : ‖z‖ ≤ t/2 := by nlinarith only [hz,ht,mul_le_mul_of_nonneg_right hu ht]
  have h : 2*‖z‖ ≤ ε*Real.exp (t/2) :=
    le_trans (b:=ε*(t/2)) (by linarith only [hz]) (mul_le_mul_of_nonneg_left
      (by linarith only [Real.add_one_le_exp (t/2)]) he)
  refine (exp_bound z).trans ?_
  refine (mul_le_mul h (Real.exp_le_exp.mpr hl) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,add_halves]

theorem tiny.fetch {z : Tagged n} {m : ℤ} {η : Face n} {p q : ℝ}
    (hψ : tiny j (ε*h/4) ψ) (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (a : Paid s j X z m I η p q) :
    ‖character ψ z-1‖ ≤ ε*Real.exp (h*(p+q)) := by
  refine exp_tiny he hu (mul_nonneg hh (add_nonneg a.nonneg.1 a.nonneg.2)) ?_
  exact (hψ.value (by positivity) a).trans_eq (by ring)

theorem tiny.test (hψ : tiny j (ε*h/4) ψ) (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (H : Guard s h j X T M) :
    Guard s (2*h) j X (fun z => character ψ z*T z - T z) (ε*M) := by
  refine ⟨((character_regular ψ).mul H.regular).sub H.regular,mul_nonneg he H.nonneg,?_⟩
  intro z m I η p q a
  rw [← sub_one_mul,norm_mul]
  refine (mul_le_mul (hψ.fetch he hu hh a) (H.le a) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [chargeFee,chargeFee,mul_assoc 2 h,two_mul,Real.exp_add]
  ring

theorem tiny.diff (hψ : tiny j (ε*h/4) ψ) (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (g : Test.Bound s (2*h) j X P N) : Test.Bound s h j X (shiftBy ψ P - P) (ε*N) := by
  refine ⟨mul_nonneg he g.nonneg,?_⟩
  intro T M H
  rw [act_sub,shift_act,← map_sub]
  exact (g.cost (hψ.test he hu hh H)).trans_eq (by ring)

end Loam
end Coarse
end Plaquette
