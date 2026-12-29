module

public import Plaquette.PlaneStatements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Differentiating the physical free energy and passing a volume-uniform stiffness interval to the thermodynamic lower limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

theorem exact_response : Equilibrium := by
  intro P I E _ _ _ _ G n k hk β _ i
  refine ⟨phaseZ_zero ..,fun t => ⟨phaseZ_real ..,phaseZ_pos G n k β i hk t,
    (free_deriv G n k β i hk t).differentiableAt⟩,?_⟩
  rw [stiffness_eq G n k β i hk]
  exact free_second G n k β i hk

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β g c A : ℝ}

theorem ordered_of (h : ∀ᶠ n in atTop, valid (Mode n P) (k n) ∧
    (∀ i, c*g^2 ≤ stiffness G n (k n) β i ∧ stiffness G n (k n) β i ≤ 113*(c*g^2)) ∧
    ∀ x y : Site n, x ≠ y →
      (∀ i j, Powers c A x y (corr G (k n) β (v i) (v j) x y)) ∧
      Powers c A x y (avgCorr G v (k n) β x y)) :
    OrderedPlane G v k β g c A := by
  refine ⟨h,fun i => ?_⟩
  have hu := isBoundedUnder_of_eventually_le (f:=atTop)
    (u:=fun n => stiffness G n (k n) β i) (h.mono fun _ hn => (hn.2.1 i).2)
  exact le_liminf_of_le hu.isCoboundedUnder_ge (h.mono fun _ hn => (hn.2.1 i).1)

theorem calibrate {u s : ℝ} (hc : 0 < c) (g : ℝ) (h₁ : 2 ≤ u) (h₂ : u ≤ 111)
    (hs : 99/100 * (c*g^2 * u) ≤ s ∧ s ≤ 101/100 * (c*g^2 * u)) :
    c*g^2 ≤ s ∧ s ≤ 113*(c*g^2) := by
  have hv : 0 ≤ c*g^2 := by positivity
  constructor <;> linarith only [hs.1,hs.2,hv,mul_le_mul_of_nonneg_left h₁ hv,
    mul_le_mul_of_nonneg_left h₂ hv]

end Result
end Plaquette
