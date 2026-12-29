module

public import Plaquette.MolTuningCell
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
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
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

def pulseFee (B : ℝ) := 12 * |B| * sixFee
theorem pulseFee_nn (B : ℝ) : 0 ≤ pulseFee B := by
  have := sixFee_pos
  unfold pulseFee
  positivity

def strength (P : Tuning) (J : Type) [Fintype J] := -P.b * (P.lam * Intra.unitJ J)^2

def billRate (P : Tuning) (J : Type) [Fintype J] (S : Shifts J O)
    (z : E → ℂ) (e : E) (o : O × Fin 6) :=
  (strength P J:ℂ) * chargePrice P.l (S.kind o.1) P.γ (z e) o.2

omit [DecidableEq J] in
theorem strength_eq (P : Tuning) (J : Type) [Fintype J] [Nonempty J] :
    strength P J * Fintype.card (Tag J) = -P.b*P.lam^2 := by
  have hp : population J ≠ 0 := by linarith [population_min J]
  rw [strength,population_eq,mul_pow,sq (Intra.unitJ J),Intra.unit_sq]
  field_simp

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.bill_limit [Nonempty J] (hP : Regular P J O δ R σ) (S : Shifts J O)
    (hz : |(z e).re| ≤ 2) :
    ∑ o : O × Fin 6, ‖billRate P J S z e o‖ * Fintype.card (Tag J) ≤ pulseFee P.cap := by
  have hh : |strength P J| *Fintype.card (Tag J) ≤ 2*P.lam^2 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tag J))),
      ← abs_mul,strength_eq,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg P.lam),
      abs_of_nonneg (by linarith [hP.lower] : 0 ≤ P.b)]
    exact mul_le_mul_of_nonneg_right hP.upper (sq_nonneg _)
  apply (sum_le_sum (g:=fun _ => 2*P.lam^2*sixFee) ?_).trans
  · simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat,pulseFee]
    linarith only [mul_le_mul_of_nonneg_right (hP.cost.trans (le_abs_self P.cap)) sixFee_pos.le]
  intro o _
  rw [billRate,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_right_comm]
  exact mul_le_mul hh (charge_limit P.l _ hP.setting.inside hz _) (norm_nonneg _) (by positivity)

end Cellar.Wire
end Mol
end Plaquette
