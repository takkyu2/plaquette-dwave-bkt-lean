module

public import Plaquette.TideValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The chemical coordinate and the quadratic dependence of the leading pressure. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

def slope (P : Tuning) := (P.jxy+P.jz)/2

include h in
theorem slope_ge : 19 ≤ slope P := by
  unfold slope;linarith [h.ok.setting.high,h.ok.setting.pos]

theorem move (P : Tuning) (σ x y : ℝ) (n r m : ℕ) :
    bulk (vary P σ y) σ n r m - bulk (vary P σ x) σ n r m =
      size n r m * slope P * (y-x) * (6+2*(x+y)) := by
  simp only [bulk,size,slope,localEnergy,driftEnergy,Tag,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,Cellar.offset,Local.detune,Tuning.jxy,Tuning.jz,Tuning.b,vary,pop]
  ring

theorem step (P : Tuning) (σ x y : ℝ) :
    P.β * (chemical (vary P σ y) - chemical (vary P σ x)) = slope P * (y-x) := by
  simp only [slope,chemical,Local.potential,Local.detune,Tuning.jxy,Tuning.jz,Tuning.b,vary]
  ring

def Thick (c r m q : ℕ) := budget c r q + Hydro.tax (pop (Label m)) ≤ pop (Label m) / 10000

theorem thick (c r q : ℕ) : ∀ᶠ m in atTop, Thick c r m q := by
  have ht : Tendsto (fun m => pop (Label m)) atTop atTop := by
    simp only [pop,Label,ZMod.card]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hh := ((tendsto_const_nhds (x:=budget c r q)).div_atTop ht).add (Hydro.tax_slim.comp ht)
  filter_upwards [hh.eventually (ge_mem_nhds (show (0:ℝ)+0 < 1/10000 by norm_num))] with m hm
  simp only [Function.comp_apply,← add_div] at hm
  rw [div_le_iff₀ (pop_pos _)] at hm
  unfold Thick
  linarith

include h in
theorem thin (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q) (n : ℕ) :
    |Real.log (weight P n r m q) - bulk P σ n r m| ≤ size n r m/10000 := by
  refine (bulk_error h hg n).trans ?_
  rw [size,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (nodes_pos ..).le

end Tide

end Track
end Plaquette
