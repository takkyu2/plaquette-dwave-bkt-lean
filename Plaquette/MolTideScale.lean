module

public import Plaquette.MolTideValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The chemical coordinate and the quadratic dependence of the leading pressure. -/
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

def slope (P : Tuning) := P.jxy*(1+P.jz.v)/2

include h in
theorem slope_ge : 19 ≤ slope P := by
  unfold slope
  have hh := h.ok.setting.high
  have hx := P.jz.length.1
  nlinarith

theorem card (J : Type) [Fintype J] :
    (Fintype.card (Edge J):ℝ) = population J*(population J-1)/2 := by
  have hh := Intra.twice_sum (J:=J) (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,population_eq] at hh
  linarith

theorem shift (J : Type) [Fintype J] [Nonempty J] (l : Levels) (x y : ℝ) :
    offsetSum J l y - offsetSum J l x =
      pop J * (rates l).J * (1 + (rates l).v) * (y^2-x^2) := by
  have ha : 0 < population J := by linarith [population_min J]
  have hb : 0 < population J-1 := by linarith [population_min J]
  simp only [offsetSum,sum_neg_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    card,shiftCost]
  rw [show pop J = population J / 2 by unfold population; ring]
  field_simp
  ring

theorem move (P : Tuning) (σ x y : ℝ) (n r m : ℕ) :
    bulk (vary P σ y) σ n r m - bulk (vary P σ x) σ n r m =
      size n r m * slope P * (y-x) * (14+2*(x+y)) := by
  have he := sub_eq_iff_eq_add.mp (shift (Label m) P.l x y)
  simp only [bulk,size,slope,localEnergy,driftEnergy,chemical,Track.bias,Tuning.jxy,Tuning.jz,
    Tuning.b,vary,population_eq,he,population]
  ring

theorem step (P : Tuning) (σ x y : ℝ) :
    P.β * ((chemical (vary P σ y) - chemical (vary P σ x))*P.g^2) = slope P * (y-x) := by
  simp only [slope,chemical,Track.bias,Tuning.jxy,Tuning.jz,Tuning.b,vary]
  ring

def Thick (c : ℝ) (r m : ℕ) := budget c r + Hydro.tax (pop (Label m)) ≤ pop (Label m) / 10000

theorem thick (c : ℝ) (r : ℕ) : ∀ᶠ m in atTop, Thick c r m := by
  have ht : Tendsto (fun m => pop (Label m)) atTop atTop := by
    simp only [pop,Label,ZMod.card]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hh := ((tendsto_const_nhds (x:=budget c r)).div_atTop ht).add (Hydro.tax_slim.comp ht)
  filter_upwards [hh.eventually (ge_mem_nhds (show (0:ℝ)+0 < 1/10000 by norm_num))] with m hm
  simp only [Function.comp_apply,← add_div] at hm
  rw [div_le_iff₀ (pop_pos _)] at hm
  unfold Thick
  linarith

include h in
theorem thin (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m) (n : ℕ) :
    |Real.log (weight P n r m c) - bulk P σ n r m| ≤ size n r m/10000 := by
  refine (bulk_error h hg n).trans ?_
  rw [size,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (nodes_pos ..).le

end Tide

end Track
end Mol
end Plaquette
