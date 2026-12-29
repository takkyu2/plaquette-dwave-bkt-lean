module

public import Plaquette.TideBox
public import Plaquette.RainVolume
public import Plaquette.HydroPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The edge normalization contributes a pressure uniform in the number of plates. -/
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

theorem bessel {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (Circle.I x 0) ∧ Real.log (Circle.I x 0) ≤ x := by
  have hh : HasSum (Circle.I x) (Real.exp x) := by
    apply Complex.hasSum_ofReal.mp
    simpa [Circle.lamp,Circle.wave,one_add_one_eq_two] using Circle.lamp_four x 0
  exact ⟨Real.log_nonneg (Circle.center hx),(Real.log_le_iff_le_exp (Circle.center_pos hx)).mpr
    (hh.summable.le_tsum 0 (fun _ _ => Circle.nonneg hx _) |>.trans_eq hh.tsum_eq)⟩

theorem edge (P : Tuning) (m q : ℕ) :
    edgeShift P (Label m) (ShiftSet q) =
      2*Fintype.card (ShiftSet q) * P.b * P.lam^2 * Cellar.outside P.l P.U P.d P.γ := by
  simp only [edgeShift,sum_const,card_univ,nsmul_eq_mul,Tag,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,mul_pow,sq (Intra.unitJ _),Intra.unit_sq,Tuning.b]
  rw [show (Fintype.card (Label m):ℝ)=pop (Label m) by rfl]
  have hh := pop_pos (Label m)
  field_simp

def edgeRate (c r q : ℕ) := maximumX c r + 13000*Fintype.card (ShiftSet q)

include h in
theorem connect :
    |Real.log (oneEdge P (Label m) (ShiftSet q))| ≤ edgeRate c r q := by
  have hx := h.ok.linkX_nn
  obtain ⟨ha,hb⟩ := bessel hx
  have hu := hb.trans (link_match h.large h.links h.ok.setting h.lambda h.lambda').2
  rw [oneEdge,Real.log_mul (inv_pos.mpr (Circle.center_pos hx)).ne' (Real.exp_pos _).ne',
    Real.log_inv,Real.log_exp,edge,edgeRate]
  refine (abs_add_le ..).trans (add_le_add (by rwa [abs_neg,abs_of_nonneg ha]) ?_)
  have h₁ : 0 ≤ P.b := by linarith [h.ok.lower]
  have h₂ : P.lam^2 ≤ 4 := by nlinarith [h.ok.lam,sq_abs P.lam,abs_nonneg P.lam]
  simp only [abs_mul,abs_of_nonneg h₁,abs_of_nonneg (sq_nonneg P.lam),Nat.abs_cast,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  refine le_trans (b:=(2:ℝ)*Fintype.card (ShiftSet q)*2*4*806) ?_ ?_
  · have := h.ok.upper
    have := (adjust_cost h.ok.matchL h.ok.setting.inside).2
    gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (ShiftSet q))]

end Tide

end Track
end Plaquette
