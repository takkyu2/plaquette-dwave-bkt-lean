module

public import Plaquette.SlopeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The logarithm and reciprocal are controlled by a common positive floor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology
set_option synthInstance.maxSize 4096
variable {X : Type} {F H : ℕ → X → ℝ → ℝ} {g h : X → ℝ → ℝ} {m : ℕ} {b : ℝ}

def logOf (f : X → ℝ → ℝ) (x : X) (t : ℝ) := Real.log (f x t)

theorem Level.inverse (hf : Level F g) (hb : 0 < b) (hg : ∀ x t, b ≤ g x t) :
    Level F⁻¹ g⁻¹ := by
  constructor
  · refine ⟨b⁻¹,by positivity,fun x t => ?_⟩
    simp only [Pi.inv_apply,abs_inv,abs_of_pos (hb.trans_le (hg x t))]
    simpa only [one_div] using one_div_le_one_div_of_le hb (hg x t)
  intro ε he
  have hp : 0 < b/2 := by positivity
  filter_upwards [hf.lower hb hg,hf.close (ε*(b/2*b)) (by positivity)] with n hn h₁ x t
  have hu := hp.trans_le (hn x t)
  have hv := hb.trans_le (hg x t)
  simp only [Pi.inv_apply]
  rw [show (F n x t)⁻¹ - (g x t)⁻¹ = (g x t - F n x t)/(F n x t * g x t) by field_simp,
    abs_div,abs_of_pos (mul_pos hu hv),div_le_iff₀ (mul_pos hu hv),abs_sub_comm]
  exact (h₁ x t).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hn x t) (hg x t) hb.le hu.le) he.le)

theorem Level.logarithm (hf : Level F g) (hb : 0 < b) (hg : ∀ x t, b ≤ g x t) :
    Level (fun n => logOf (F n)) (logOf g) := by
  constructor
  · obtain ⟨a,ha,h₁⟩ := hf.bound
    refine ⟨(a+b)/b + |Real.log b|,by positivity,fun x t => ?_⟩
    apply le_trans (via (logOf g x t) (Real.log b))
    refine add_le_add_left ((le_div_iff₀ hb).mpr ?_) _
    apply (SpinWave.log_lip hb (hg x t) le_rfl).trans
    exact (abs_sub ..).trans (add_le_add (h₁ x t) (abs_of_pos hb).le)
  intro ε he
  have hp : 0 < b/2 := by positivity
  filter_upwards [hf.lower hb hg,hf.close (ε*(b/2)) (by positivity)] with n hn h₁ x t
  exact (mul_le_mul_iff_of_pos_right hp).mp
    ((SpinWave.log_lip hp (hn x t) ((half_le_self hb.le).trans (hg x t))).trans (h₁ x t))

end Slope
end Plaquette
