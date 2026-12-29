module

public import Plaquette.MolPanPanel
public import Plaquette.MolJadeTriangle
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! For a nearby pair one auxiliary point lies in the controlled range of both endpoints. -/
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

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

theorem gain_tiny (hc : mega^2 ≤ (c:ℝ)) (hk : (c:ℝ) ≤ K) (hd : R (x-y) ≤ 40320000) :
    gain K x y ≤ 101/100 := by
  have hh : Big mega := le_rfl
  have ht : (10:ℝ)^80 ≤ c := by
    convert (pow_le_pow_left₀ (by norm_num) hh.base 2).trans hc using 1;norm_num
  have hs : (R (x-y):ℝ) ≤ 40320000 := by exact_mod_cast hd
  have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+(R (x-y):ℝ))
  have hd' := Height.resistance_upper x y
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_trans
    (Real.exp_bound_div_one_sub_of_interval (x:=1/1000) (by norm_num) (by norm_num)) (by norm_num))
  rw [div_le_iff₀ (by linarith : 0 < 2*K)]
  linarith

end Track
end Mol
end Plaquette
