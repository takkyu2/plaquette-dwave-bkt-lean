module

public import Plaquette.MolPulseOn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every inactive bond contributes precisely the scalar Bessel exponent. -/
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

def blank (x : ℝ) (z : ℂ) := (x:ℂ) * Complex.cosh (2*z)

omit [DecidableEq V] in
theorem lift_inactive (P : Tuning) (L : Seating V J ρ) (v u : V)
    (i j : Tag J) (c : Fin 6) :
    liftPair P L v u i j c false = (send c).sample P.r P.γ •
      ((receive c).sample P.r P.γ • (1:CM (Fock ρ))) := by
  simp only [liftPair,Tuning.moveCell,event,Bool.false_eq_true,ite_false,map_smul,map_one,
    Matrix.smul_mul,one_mul]

omit [DecidableEq V] in
theorem total_inactive (P : Tuning) (L : Seating V J ρ) (v u : V)
    (i j : Tag J) (d₀ : Bool) (z : ℂ) :
    (∑ c, chargePrice P.l d₀ P.γ z c • liftPair P L v u i j c false) =
      (-((Jw P.l d₀ * P.r^2:ℝ):ℂ) * Complex.cosh (2*z)) • (1:CM (Fock ρ)) := by
  simp only [lift_inactive,← Complex.coe_smul,smul_smul,← mul_assoc,← sum_smul,
    chargePrice,total_sample]

omit [DecidableEq E] [DecidableEq O] in
theorem burst_off [Nonempty J] (P : Tuning) (G : RouteMap V E) (S : Shifts J O)
    (L : Seating V J ρ) (z : E → ℂ) (e : E) :
    burst P G S L z e false = blank (P.linkX O) (z e) • (1:CM (Fock ρ)) := by
  rw [burst_arrange]
  simp only [total_inactive,sum_const,card_univ,← Complex.coe_smul,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,blank,Tuning.linkX,← sum_smul]
  congr 1
  have hv := congrArg Complex.ofReal (strength_eq P J)
  have hb := congrArg Complex.ofReal (balanced S P.l)
  push_cast at hv hb ⊢
  simp only [← mul_sum,← sum_mul,Finset.sum_neg_distrib]
  rw [hb]
  linear_combination
    -((Fintype.card O:ℂ) * (rates P.l).J * P.r^2 * Complex.cosh (2*z e)) * hv

end Cellar.Wire
end Mol
end Plaquette
