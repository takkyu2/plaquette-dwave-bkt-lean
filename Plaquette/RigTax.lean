module

public import Plaquette.LineTake
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The microscopic chemical potential and the residual scalar per small cell. -/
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

variable {M₀ : Tag J → Rep κ} [Nonempty J]

omit [DecidableEq J] [Nonempty J] in
theorem total_tax (M : Tag J → Rep κ) (l : Levels) (U d γ : ℝ) :
    (∑ e, Intra.extra M l U d γ e) = pop J •
      ((-detune l U d γ) • (∑ i, (M i).atSite volts) +
        (pop J * Cellar.offset l U d γ) • (1:Sq κ)) := by
  simp only [Intra.extra,tax,Intra.left,Intra.right,Tag,Fintype.sum_prod_type,
    Fintype.sum_bool,smul_add,sum_add_distrib,sum_const,card_univ,← Finset.smul_sum,
    ← Nat.cast_smul_eq_nsmul ℝ,pop,Fintype.card_prod,Nat.cast_mul]
  module

omit [DecidableEq J] in
theorem total_detune (M : Tag J → Rep κ) (l : Levels) (U d γ : ℝ) :
    Intra.V M l U d γ = (-detune l U d γ) • (∑ i, (M i).atSite volts) +
        (pop J * Cellar.offset l U d γ) • (1:Sq κ) := by
  rw [Intra.V,total_tax,inv_smul_smul₀ (by unfold pop;positivity)]

variable (P : Tuning)
def driftEnergy := 3*detune P.l P.U P.d P.γ * P.g^2 - bottom P.l.X P.l.Y
def localEnergy (J : Type) [Fintype J] :=
  (Fintype.card (Tag J):ℝ) * driftEnergy P + P.g^2*(pop J * Cellar.offset P.l P.U P.d P.γ)

theorem plate_potential :
    base P.l P.U P.d + P.g^2 • ((-detune P.l P.U P.d P.γ) • volts) =
      Local.localH P.U P.d (potential P.l P.U P.d P.g P.γ) + driftEnergy P • (1:Op Orb) := by
  simp only [base,Local.shifted,volts,driftEnergy,Local.localH,potential]
  module

omit [DecidableEq J] in
theorem true_electron (M : Tag J → Rep κ) :
    Intra.trueH M P.l P.U P.d P.γ P.g =
      (∑ i, (M i).atSite (Local.localH P.U P.d (potential P.l P.U P.d P.g P.γ))) +
        P.g • Intra.T M + localEnergy P J • (1:Sq κ) := by
  have he := sum_congr (s₁:=univ) (s₂:=univ) rfl fun i _ => congrArg (M i).atSite (plate_potential P)
  simp only [map_add,map_smul,map_one,sum_add_distrib,← Finset.smul_sum,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ] at he
  rw [Intra.trueH,total_detune,core,localEnergy]
  rw [eq_sub_iff_add_eq.mpr he]
  module
end Cellar.Wire
end Plaquette
