module

public import Plaquette.CloudSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Longitudinal and transverse entries of the two-molecule cell, in the physical charge convention. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

open Crown
abbrev Tile (κ : Type) [Fintype κ] [DecidableEq κ] := Bool → Spot κ
def inside (f : Spot κ → Spot κ → ℝ) (r : Tile κ) := f (r false) (r true)
def joint (f : Spot κ → Spot κ → ℝ) (r s : Tile κ) (t : Bool) :=
  f (r false) (s false) + f (r true) (s true) +
    (if t then -(f (r false) (s true) + f (r true) (s false))
     else f (r false) (s true) + f (r true) (s false))

variable (μ : Sq κ →ₗ[ℝ] ℝ)
def xy (R S : Spot κ) := μ (lateral R S)
def zz (R S : Spot κ) := μ (long R S)
def aVal (r : Tile κ) := (1+inside (xy μ) r)/8
def zVal (r : Tile κ) := (1+4*inside (zz μ) r)/8
def bVal (r s : Tile κ) (t : Bool) := joint (xy μ) r s t/16
def qVal (r s : Tile κ) (t : Bool) := -(joint (zz μ) r s t)/4

def tiles (M : Pin → Spot κ) (i : Hub) (t : Bool) := M (i,t)

theorem pair_split (x : X) (i : Hub) (t : Bool) :
    pair x i t = poleBit (x (i,false)) +
      if t then -poleBit (x (i,true)) else poleBit (x (i,true)) := by
  cases t <;> cases a : x (i,false) <;> cases b : x (i,true) <;> norm_num [pair,a,b,poleBit]

theorem pole_sq (t : Bool) : poleBit t ^ 2 = 1/4 := by
  cases t <;> norm_num [poleBit]

theorem cell_square (x : X) (i : Hub) :
    pair x i false * pair x i false =
      1/2 + 2 * (poleBit (x (i,false)) * poleBit (x (i,true))) := by
  rw [pair_split]
  simp only [Bool.false_eq_true,ite_false]
  nlinarith only [pole_sq (x (i,false)),pole_sq (x (i,true))]

variable {μ} {M : Pin → Spot κ} (h : Distinct M) (l : Law μ)
include h

include l in
theorem read_band (i : Hub) : band (marginal M μ) i = aVal μ (tiles M i) := by
  rw [band,marginal_one h l,read_hop h μ (by simp : (i,false) ≠ (i,true))]
  rfl

include l in
theorem read_square (i : Hub) : square (marginal M μ) i = zVal μ (tiles M i) := by
  unfold square
  simp only [cell_square,add_mul,sum_add_distrib,mul_assoc (2:ℝ),← mul_sum]
  rw [read_zz h μ (by simp : (i,false) ≠ (i,true))]
  rw [show ∑ x, marginal M μ x x = 1 from marginal_one h l]
  unfold zVal inside zz tiles
  ring

theorem read_across (i : Leg) (t : Bool) :
    across (marginal M μ) t i = bVal μ (tiles M none) (tiles M (some i)) t := by
  have he (a b : Bool) : ((none : Hub),a) ≠ (some i,b) := by simp
  simp only [across,same,other,bridge,read_hop h μ (he _ _)]
  rfl

theorem read_vertical (i : Leg) (t : Bool) :
    vertical (marginal M μ) t i = qVal μ (tiles M none) (tiles M (some i)) t := by
  have he (a b : Bool) : ((none : Hub),a) ≠ (some i,b) := by simp
  cases t <;> simp only [vertical,pair_split,ite_true,Bool.false_eq_true,ite_false,
    mul_add,add_mul,mul_neg,neg_mul,sum_add_distrib,sum_neg_distrib,
    read_zz h μ (he _ _),qVal,joint,zz,tiles] <;> ring

end Stellar
end Plaquette
