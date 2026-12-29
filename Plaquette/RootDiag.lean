module

public import Plaquette.DeltaField
public import Plaquette.BankOffset
public import Plaquette.RushVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Resolve the chemical tilt at the level of each full Fock diagonal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor Track Flux
open scoped Matrix.Norms.Operator
variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
variable {c d : Cell P I E} {a : ℝ} (β : ℝ)

theorem full_mass (c : Cell P I E) (n : ℕ) :
    Charge.massT (Charge.field c β (seamArg 0 : Bond n → ℝ)) = Z none (H c n) β := by
  have hh := baseZ_zero c n none β (full_ok _)
  rw [baseZ_eq c n none β (full_ok _),← field_unit] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

theorem Offset.diagonal_entry (h : Offset c d a) (z : LinkField n)
    (i : Fock (Mode n P)) :
    let j : Full (Mode n P) := ⟨i,Or.inl rfl⟩
    exp (matrix d β z none) j j =
      ↑(Real.exp (β*a*i.card)) * exp (matrix c β z none) j j := by
  let u : At (Mode n P) i.card := ⟨i,Or.inr rfl⟩
  change toAt i.card (exp (matrix d β z none)) u u =
    ↑(Real.exp (β*a*i.card)) * toAt i.card (exp (matrix c β z none)) u u
  rw [(conserved d β z).heat_at,(conserved c β z).heat_at,at_sector,at_sector,
    h.shifted,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    Cellar.Wire.scalar_exp,Matrix.mul_smul,mul_one,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_exp]

theorem Offset.diagonal_change (h : Offset c d a) (i : Fock (Mode n P)) :
    Charge.diagonalWeight (Charge.field d β (seamArg 0 : Bond n → ℝ)) i =
      Real.exp (β*a*i.card) * Charge.diagonalWeight (Charge.field c β (seamArg 0 : Bond n → ℝ)) i := by
  have hh := h.diagonal_entry β (traceField (inR 0) : LinkField n) i
  dsimp only at hh
  rw [← field_value,← field_value,← view_exp,← view_exp] at hh
  have he : exp (Charge.field d β (seamArg 0 : Bond n → ℝ)) i i =
      ↑(Real.exp (β*a*i.card)) * exp (Charge.field c β (seamArg 0 : Bond n → ℝ)) i i := hh
  rw [Charge.diagonal_eq (Charge.field_herm ..),Charge.diagonal_eq (Charge.field_herm ..),
    ← Complex.ofReal_mul,Complex.ofReal_inj] at he
  exact he

end Bank
end Plaquette
