module

public import Plaquette.TuningCell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform sum over the shifts, the six local charges and all plate labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

def pulseFee (O : Type) [Fintype O] := Fintype.card (O × Fin 6) * (16*sixFee)
theorem pulseFee_nn (O : Type) [Fintype O] : 0 ≤ pulseFee O := by
  have := sixFee_pos
  unfold pulseFee
  positivity

def strength (P : Tuning) (J : Type) [Fintype J] := -P.b * (P.lam * Intra.unitJ J)^2

def billRate (P : Tuning) (J : Type) [Fintype J] (z : E → ℂ) (e : E) (o : O × Fin 6) :=
  (strength P J:ℂ) * chargePrice P.l P.U P.d P.γ (z e) o.2

omit [DecidableEq J] in
theorem strength_eq (P : Tuning) (J : Type) [Fintype J] [Nonempty J] :
    strength P J * Fintype.card (Tag J) = -2*P.b*P.lam^2 := by
  have hp := (pop_pos J).ne'
  rw [strength,Fintype.card_prod,Fintype.card_bool,mul_pow,sq (Intra.unitJ J),
    Intra.unit_sq,Nat.cast_mul,Nat.cast_ofNat]
  unfold pop at *
  field_simp

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.bill_limit [Nonempty J] (hP : Regular P J O δ R σ) (hz : |(z e).re| ≤ 2) :
    ∑ o : O × Fin 6, ‖billRate P J z e o‖ * Fintype.card (Tag J) ≤ pulseFee O := by
  have hh : |strength P J| *Fintype.card (Tag J) ≤ 16 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tag J))),
      ← abs_mul,strength_eq,abs_mul,abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (by linarith [hP.lower] : 0 ≤ P.b)]
    have hu := pow_le_pow_left₀ (abs_nonneg P.lam) hP.lam 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hP.upper (by norm_num : (0:ℝ) ≤ 2)) hu
      (by positivity) (by norm_num)).trans (by norm_num)
  apply (sum_le_sum (g:=fun _ => 16*sixFee) ?_).trans_eq
  · simp [pulseFee]
  intro o _
  rw [billRate,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_right_comm]
  exact mul_le_mul hh (charge_limit hP.matchL hP.setting.inside hz _) (norm_nonneg _) (by norm_num)

end Cellar.Wire
end Plaquette
