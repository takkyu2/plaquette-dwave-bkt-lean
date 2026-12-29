module

public import Plaquette.MolPanLeader
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Uniform powers in the real intensity C from the two-dimensional resistance bounds. -/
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

def faster (c : ℝ) := (1344000:ℝ)/c

theorem faster_range (hc : mega^2 ≤ (c:ℝ)) : 0 < faster c ∧ faster c < 1/4 := by
  have hh : Big mega := le_rfl
  have ht : (10:ℝ)^80 ≤ c := by convert (pow_le_pow_left₀ (by norm_num) hh.base 2).trans hc using 1;norm_num
  have hu : (0:ℝ) < c := by linarith
  rw [faster]
  exact ⟨by positivity,(div_lt_iff₀ hu).mpr (by linarith)⟩

theorem average_above {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)} {D : ℝ}
    (hl : ∀ i j, D ≤ corr G none β (corner r i) (corner r j) x y) :
    D ≤ avgCorr G (corner r) none β x y := by
  rw [avgCorr_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => sum_le_sum fun j _ => hl i j)) (sq_nonneg _))
  have hc : 0 < (Fintype.card (Copy m) : ℝ) := by rw [card_copy]; positivity
  simp only [sum_const,card_univ,nsmul_eq_mul]
  apply le_of_eq
  field_simp

def slow (c : ℝ) : ℝ := 1/(64000*c)

theorem scaled (hc : (0:ℝ) < c) (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) (x y : Site n) :
    (1+(R (x-y):ℝ))^(-faster c) ≤ (gain K x y)⁻¹ ∧
    (gain K x y)⁻¹ ≤ (1+(R (x-y):ℝ))^(-slow c) := by
  have ht : 0 < 1+(R (x-y):ℝ) := by positivity
  have hp := hc.trans_le hl
  have hv := Real.log_nonneg (show (1:ℝ) ≤ 1+R (x-y) by simp)
  have h₁ := Height.resistance_upper x y
  have h₂ := Height.resistance_lower x y
  rw [Horizon.gain,← Real.exp_neg,Real.rpow_def_of_pos ht,Real.rpow_def_of_pos ht,
    Real.exp_le_exp,Real.exp_le_exp,mul_neg,mul_neg,neg_le_neg_iff,neg_le_neg_iff]
  constructor
  · refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ 2*K)).trans ?_
    rw [faster,show Real.log (1+(R (x-y):ℝ))*(1344000/c)=
      2688000*Real.log (1+(R (x-y):ℝ))/(2*c) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold bound at hu
  rw [slow,show Real.log (1+(R (x-y):ℝ))*(1/(64000*c))=
    Real.log (1+(R (x-y):ℝ))/8/(2*(4000*c)) by ring]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2*K)
    (by linarith)).trans (div_le_div_of_nonneg_right h₂ (by positivity))

theorem clean (hc : (0:ℝ) < c) (hl : (c:ℝ) ≤ K) (hu : K ≤ bound c) (x y : Site n)
    (hm : 1/256 < α) (hn : α ≤ 1/4) {s : ℝ}
    (hs : 89/100*α ≤ gain K x y * s ∧ gain K x y * s ≤ 111/100*α) :
    1/320 * (1+(R (x-y):ℝ))^(-faster c) ≤ s ∧
      s ≤ 1/3 * (1+(R (x-y):ℝ))^(-slow c) := by
  obtain ⟨ha,hb⟩ := scaled hc hl hu x y
  have hp := gain_pos K x y
  constructor
  · refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/320)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hp];linarith [hs.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← div_eq_mul_inv,le_div_iff₀ hp];linarith [hs.2]

end Track
end Mol
end Plaquette
