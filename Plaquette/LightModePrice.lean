module

public import Plaquette.LightRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The discrete infrared inequality gives the required price in every nonconstant mode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

open Matrix Tensor Plaquette.Lattice Plaquette.Lattice.Time Plaquette.Lattice.Time.Band Surface
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {β α : ℝ}

variable [NeZero n]

theorem mode_current {t : Mode n d} (ht : t.1 ≠ 0) :
    ∃ f, lap f = field t ∧ 2*n*dir f f = traceRate t * size t := by
  obtain ⟨f,hf,_⟩ := poisson (w:=field t) (wave_charge ht t.2)
  refine ⟨f,hf,?_⟩
  have he := spectral_pair t.1 t.2 f
  rw [hf] at he
  rw [← lap_apply,hf]
  change 2*n * (∑ x, wave t.1 t.2 x * f x) =
    (1-speed t.1)⁻¹ * (∑ x, wave t.1 t.2 x ^ 2)
  simp only [field,sq,symbolL] at he ⊢
  have hs : 0 < 1-speed t.1 :=
    sub_pos.mpr (lt_of_le_of_ne (abs_le.mp (speed_bound t.1)).2 (mt speed_one.mp ht))
  rw [← div_eq_inv_mul,eq_div_iff hs.ne']
  linarith only [he]

theorem rate_strict {t : Mode n d} (ht : t.1 ≠ 0) : 0 < energyRate t :=
  Real.sqrt_pos.mpr (sub_pos.mpr
    (lt_of_le_of_ne (abs_le.mp (speed_bound t.1)).2 (mt speed_one.mp ht)))

theorem estimate {H : Sq κ} {B : Grid n d → Sq κ} {R : Readings n d (N+1)}
    (hr : ∀ u v, u ≠ v → ∀ w : Grid n d → ℝ,
      Time.pair H β (lag u v) (mix w B) (mix w B) = formOf (R u v) w)
    (hi : ∀ f, 80*((N:ℝ)+1)*α*formOf (full R) (lap f) ≤
        (1.001/4) * (2*n*dir f f)) :
    Admits (fun t => amount H β α N (mix (field t) B)) (debit α R) := by
  intro t ht
  obtain ⟨f,hf,he⟩ := mode_current ht
  have hh := hi f
  rw [hf,he] at hh
  dsimp only
  rw [split_price hr]
  exact add_le_add hh le_rfl

end Light
end Crystal
end Plaquette
