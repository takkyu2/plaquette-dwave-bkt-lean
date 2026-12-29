module

public import Plaquette.MolVaporVary
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Three-term representation of the whole one-cell exponent, on any CAR embedding. -/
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

open Coarse.Sky
open Plaquette.Cellar.Wire.Vapor
namespace Vapor
variable {m n x y K W₀ ε : ℝ} {f g₀ : ℝ → CM κ} {p q : ℝ → ℂ}

open Plaquette.Mol.Track (bias chemical offsetSum total_detune)

def voltage (P : Tuning) (x : ℝ) := P.b * bias P.l x
def rest (P : Tuning) (J : Type) [Fintype J] (x : ℝ) :=
  -P.b * offsetSum J P.l x

theorem bias_germ (l : Levels) : Air.Germ x (bias l) := by
  unfold Plaquette.Mol.Track.bias
  simp only [div_eq_mul_inv]
  exact ((Air.Germ.const _).mul (Air.Germ.id _)).mul (Air.Germ.const _)

theorem voltage_germ (P : Tuning) : Air.Germ x (voltage P) :=
  (Air.Germ.const _).mul (bias_germ _)

theorem offset_germ (l : Levels) (J : Type) [Fintype J] : Air.Germ x (offsetSum J l) := by
  have hh : Air.Germ x (fun t => shiftCost J (rates l).J (rates l) t) := by
    simp only [shiftCost,div_eq_mul_inv]
    exact ((Air.Germ.const _).sub
      ((Air.Germ.const _).mul ((Air.Germ.const _).mul (Air.Germ.id _).sq))).mul (Air.Germ.const _)
  unfold offsetSum
  simp only [sum_neg_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact (Air.Germ.const _).mul
    ((Air.Germ.const _).add ((Air.Germ.const _).mul hh)).neg

theorem rest_germ (P : Tuning) (J : Type) [Fintype J] : Air.Germ x (rest P J) :=
  (Air.Germ.const _).mul (offset_germ ..)

def fixedBlock (P : Tuning) (H : Tag J → Rep κ) :=
  (-P.β) • (core H P.l P.U P.d + P.g • Intra.T H)
def voltBlock (H : Tag J → Rep κ) := ∑ i, (H i).atSite volts
def fixedFee (P : Tuning) (J : Type) [Fintype J] :=
  |P.β| * (Fintype.card (Tag J) * blockPrice + |P.g| * (Fintype.card (Edge J)*16))
def voltFee (J : Type) [Fintype J] := Fintype.card (Tag J)*‖volts‖

omit [DecidableEq J]
theorem actual [Nonempty J] (P : Tuning) (H : Tag J → Rep κ) (hh : Back H) (x : ℝ) :
    Intra.exact H P.l P.U P.d x P.g P.β =
      fixedBlock P H + voltage P x • voltBlock H + rest P J x • (1:Sq κ) := by
  simp only [Intra.exact,Intra.trueH,total_detune _ hh,fixedBlock,voltage,voltBlock,rest,Tuning.b]
  module

theorem fixed_bound [Nonempty J] (P : Tuning) (hl : Matches P.l P.U P.d) (H : Tag J → Rep κ) :
    ‖fixedBlock P H‖ ≤ fixedFee P J := by
  have ht : ‖Intra.T H‖ ≤ Fintype.card (Edge J)*16 := by
    simpa only [one_mul] using! by_scale (Intra.unit_cost J) (sum_norm fun e =>
      short_beam (H (Intra.left e)) (H (Intra.right e)))
  exact by_scale (abs_neg P.β).le (plus_cap (core_cost H hl) (by_scale le_rfl ht))

theorem volt_bound (H : Tag J → Rep κ) : ‖voltBlock H‖ ≤ voltFee J :=
  sum_norm fun i => embedded_norm (H i).atSite (fun _ => ((H i).tr _).symm) _

end Vapor

end Cellar.Wire
end Mol
end Plaquette
