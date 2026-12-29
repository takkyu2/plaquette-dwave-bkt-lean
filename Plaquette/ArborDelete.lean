module

public import Plaquette.JadeNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two-sided control when deleting one edge at arbitrary real phases. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}


theorem below {g : Part n → ℝ} (h : Gentle n g) (he : e ∈ S) :
    (1-2*Seed.Coat.leak)*total g (S.erase e) ≤ total g S :=
  h.local_step he fun _ _ => h.safe _

theorem above {g : Part n → ℝ} (h : Gentle n g) (he : e ∈ S) :
    total g S ≤ (1+2*Seed.Coat.leak)*total g (S.erase e) := by
  have hd := h.safe (S.erase e)
  have hp := h.pay e S
  have hl : ∑ A ∈ pinned (near n) S e,
      g A * total g (exterior (near n) S A) ≤ 2*Seed.Coat.leak * total g (S.erase e) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hd.1.le)
    rw [sum_mul]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨hs,he',_⟩ := mem_pinned.mp hA
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (hd.off he hs he') (h.safe _).1.le (abs_nonneg _)
  linarith only [hl,(h.1.restrict (subset_univ S)).pin e]

theorem kernel_upper (ha : Big a) (N : ℕ) (t : ℝ) :
    (kernel a N t).re ≤ ∑' k, base a k := by
  rw [expand]
  refine (Complex.re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  refine le_trans (sum_le_sum ?_) ((Angular.absolute ha).sum_le_tsum
    (Theta.band N) (fun k _ => (show 0 < base a k from Real.exp_pos _).le))
  intro k _
  rw [harmonic,norm_mul,ray_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < base a k from Real.exp_pos _)]

end Arbor
end Plaquette
