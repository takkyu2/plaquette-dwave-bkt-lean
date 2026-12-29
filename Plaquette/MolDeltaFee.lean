module

public import Plaquette.MolDeltaCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two absolute error conditions hold on the full imaginary fugacity circle. -/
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

def lowError (p : ℝ) (n : ℕ) := 2*gap p n ≤ 1/(Plaquette.side n:ℝ)^2

theorem low (p : ℝ) : ∀ᶠ n in atTop, lowError p n := by
  have hh := (Horizon.goes_away p 2).mul_const (2*grant p)
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [lowError,le_div_iff₀ (pow_pos (side_pos n) _)]
  unfold gap
  change (Plaquette.side n:ℝ)^2 * Horizon.leak p n * (2*grant p) ≤ 1 at hn
  linarith only [hn]

def modelSeries (P : Tuning) (c : ℝ) (X : Matter n r m) (o : Winding) (b : Bool) : ℂ → ℂ :=
  if b then series P c X true o else 0

theorem area (n r m : ℕ) : (Plaquette.side n:ℝ)^2 ≤ Charge.count (Modes n r m) := by
  change _ ≤ (Fintype.card (Site n × Molecule.Orb r m × Bool):ℝ)
  rw [Fintype.card_prod,card_site,Nat.cast_mul,Nat.cast_pow]
  exact le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α:=Molecule.Orb r m × Bool)))

include h
theorem part_error (hx : Bank.Visible X) (ho : b₀ = true ∨ o ∉ Set.range twice)
    (t : ℝ) (u : Bool) :
    |Bank.part u (series P c X false o (Cloud.angle t) - modelSeries P c X o b₀ (Cloud.angle t))| ≤
      gap (expense P r m c) n * weight P n r m c := by
  have he := remove h hx (Bank.multiplier_le t u) o
  rw [Bank.part_sub,series,Bank.split_jet]
  cases b₀
  · rw [modelSeries,ite_eq_right (by decide),Pi.zero_apply,
      show Bank.part u 0 = 0 by cases u <;>rfl,sub_zero]
    exact he.2 (ho.resolve_left (by decide))
  rw [modelSeries,ite_eq_left rfl,series,Bank.split_jet]
  exact he.1

theorem charged (hx : Bank.Visible X) (ho : b₀ = true ∨ o ∉ Set.range twice)
    (he : lowError (expense P r m c) n) (hT : Charge.rate (hub P r m c) P.β ≤ T) :
    Brook.ArcFee (weight P n r m c) (1/(Plaquette.side n:ℝ)^2)
      (Bank.toll (expense P r m c) T/(Plaquette.side n:ℝ)^2)
      (series P c X false o) (modelSeries P c X o b₀) := by
  constructor
  · intro t _
    refine (Bank.joined (part_error h hx ho t)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (pos ..).le
  intro t ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (side_pos n) _),mul_comm,← mul_assoc]
  refine le_trans ?_ (Bank.jet_fee _ _ X o t hT h.e.le hx ht)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (area n r m) (sq_nonneg _))
    (norm_nonneg _)

end Tide

end Track
end Mol
end Plaquette
