module

public import Plaquette.MolDeltaFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform rates for charge rotations and for the logarithm of the selected partition function. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

namespace Tide
open Angular

open Plaquette.Mol.Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

theorem rates (P : Tuning) (σ : ℝ) (r m : ℕ) (c : ℝ) :
    ∃ T : ℝ, ∀ s, |s| ≤ 201/500 → Charge.rate (hub (vary P σ s) r m c) P.β ≤ T := by
  let f (s : ℝ) := Charge.rate (hub (vary P σ s) r m c) P.β
  have hf : Continuous f := by
    unfold f Charge.rate Charge.innerRate Charge.outerRate Charge.localRate
    simp only [hub,Molecule.model,chemical,vary,Track.bias]
    fun_prop
  obtain ⟨T,hT⟩ := (isCompact_Icc (a:=-(201/500:ℝ)) (b:=201/500)).bddAbove_image hf.continuousOn
  exact ⟨T,fun s hs => hT ⟨s,abs_le.mp hs,rfl⟩⟩

def tariffR (K : ℝ) (r : ℕ) := 2*Real.log (K^(4*r+3)) + 10

theorem tariff_pos (hK : 1 ≤ K) (r : ℕ) : 0 < tariffR K r := by
  unfold tariffR
  linarith [Real.log_nonneg (one_le_pow₀ hK (n:=4*r+3))]

theorem price (hK : 1 ≤ K) (n r : ℕ) :
    Rain.factor K n r ≤ Real.exp (tariffR K r * (Plaquette.side n:ℝ)^2) := by
  have hp : 0 < K := by linarith
  have he : Rain.totalK K n r =
      Real.exp ((Plaquette.side n:ℝ)^2 * Real.log (K^(4*r+3))) := by
    rw [Rain.extent,← Nat.cast_pow,Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [Rain.factor,he,Mist.limitCost,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    Coarse.Sky.wall,tariffR]
  have ht : (1:ℝ) ≤ Plaquette.side n := by
    exact_mod_cast (show 1 ≤ Plaquette.side n by unfold Plaquette.side;omega)
  linarith [one_le_pow₀ ht (n:=2)]

end Tide

end Track
end Mol
end Plaquette
