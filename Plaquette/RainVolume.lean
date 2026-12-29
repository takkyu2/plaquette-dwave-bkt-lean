module

public import Plaquette.RainLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Factor the extensive scalar into a constant Fock dimension and bounded one-node and one-edge terms. -/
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

open Cellar.Wire.Vapor
namespace Rain
variable {s o d₀ K L M α δ₀ v₀ ε₀ : ℝ}

variable (Z : Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)

def dim (n r m : ℕ) : ℝ := Fintype.card (Fock (Modes n r m))
def volume (P : Tuning) (n r m q : ℕ) :=
  (oneNode P (Label m))⁻¹ ^ Fintype.card (Point n r) *
    (oneEdge P (Label m) (ShiftSet q))⁻¹ ^ Fintype.card (Leg n r)
def totalK (K : ℝ) (n r : ℕ) := K ^ Fintype.card (Point n r) * K ^ Fintype.card (Leg n r)

theorem expanded (P : Tuning) (n r m q : ℕ) (hr : 2 ≤ r) :
    common hr P n m q = dim n r m * volume P n r m q := by
  rw [common,Wire.reduced,support_all]
  simp only [pathNorm,energyShift,sum_const,card_univ,nsmul_eq_mul,Real.exp_add,Real.exp_nat_mul,
    _root_.mul_inv_rev,inv_inv,dim,volume,oneNode,oneEdge,mul_pow,inv_pow]
  ring

theorem extent (K : ℝ) (n r : ℕ) :
    totalK K n r = (K^(4*r+3))^(side n ^ 2) := by
  rw [totalK,← pow_add,← pow_mul]
  congr 1
  unfold Point Leg
  rw [Fintype.card_prod,card_site,card_bead,Fintype.card_prod,card_bond,Fintype.card_fin]
  ring

namespace Zone
include Z hs
theorem volume_pair (n : ℕ) {ψ : ℝ → ℝ} (hp : Air.Holds s δ₀ K ψ) :
    Air.Pair δ₀ (totalK K n r * totalK K n r) K
      (fun t => (volume (vary P σ (s+t)) n r m q:ℂ))
      (fun t => (ψ (s+t):ℂ) * volume (vary P σ (s+t)) n r m q) := by
  let W := Z.board hs
  let A := Fintype.card (Point n r)
  let D := Fintype.card (Leg n r)
  have hh := Air.Box.mul (scalar W.nodeInv A) (scalar W.linkInv D)
  have hg := Air.Box.mul (scalar W.node A) (scalar W.link D)
  refine Air.pair_factor (g:=fun t => ((oneNode (vary P σ (s+t)) (Label m)^A:ℝ):ℂ) *
      ((oneEdge (vary P σ (s+t)) (Label m) (ShiftSet q)^D:ℝ):ℂ))
    Z.base (hh.congr (fun t _ => (Complex.ofReal_mul _ _).symm)) hg hp ?_
  intro t ht
  have hu := (Z.within hs ht).1
  have h₁ := (node_pos (vary P σ (s+t)) (Label m)).ne'
  have h₂ := (Vapor.edge_pos hu.ok).ne'
  simp only [volume,← Complex.ofReal_mul,A,D,inv_pow]
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (pow_ne_zero _ h₁),mul_inv_cancel₀ (pow_ne_zero _ h₂)]
  simp

end Zone

end Rain


end Track
end Plaquette
