module

public import Plaquette.GleamSquare
public import Plaquette.EnergyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The electronic kinetic energy per square is of exchange order. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

open Crystal
open Crystal.Flow (length length_pos)
variable {n d : ℕ} {i j : Fin n} {b : Cycle d}

open Local Plaquette.Lattice
open scoped Matrix.Norms.L2Operator

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)
variable (hg : 0 < g) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
include hd hn hg hb hc

theorem square_edge (i : Fin n) (x : Grid n d) (j : Fin 64) :
    |distribution n d 64 g β (external 64 i x j)| ≤ 12800000*g := by
  let G := network hd hn
  let e : Strut n d 64 := .inr (i,x,j)
  have he : G.T e = external 64 i x j := by unfold G; rw [strut_T]; rfl
  rw [← actual hd hn,← he]
  have h := G.law g β
  have hu := G.pair_cold h (by positivity : 0 ≤ 200000*g) (G.cold hg.le hb hc) e
  have hx := (h.tail_miss (G.P_proj e) (G.PTP e)).trans
    (mul_le_mul_of_nonneg_left (G.T_norm e) (by positivity))
  linarith only [hx,hu]

theorem square_cost (i : Fin n) (x : Grid n d) :
    distribution n d 64 g β (Crystal.near (Tile 64) g i x) ≤ 4*10^9*g^2 := by
  have ht := sum_le_sum (s:=univ) fun j _ => (abs_le.mp (square_edge hd hn hg hb hc i x j)).1
  have he := near_eq (M:=64) g i x
  have hu := congrArg (distribution n d 64 g β) he
  simp only [map_neg,map_smul,smul_eq_mul,map_sum] at hu
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  norm_num at ht
  linarith only [hu,mul_le_mul_of_nonneg_left ht hg.le,sq_nonneg g]

open scoped Matrix.Norms.Operator in
theorem square_response (hn' : 2 ≤ n) (i : Fin n) (b : Cycle d) :
    Mirror.response β (Crystal.Z (squares 64 tuned g) g β i b) ≤ 10^9*g^2*length d^(n-2) := by
  let U := squares 64 tuned g
  have he : Crystal.Z U g β i b = fun t =>
      (exp (β • driven (∑ x, home U x) (through (Tile 64) g) i b t)).trace := by
    funext t
    rw [Crystal.Z,threaded,neg_smul,smul_neg,neg_neg]
  rw [he]
  apply control hn' hb (neutral U i b) (fun j x => transfer _ _ _ _ _)
  · rw [current_sum]
    exact (generator_sym hd hn g).neg
  intro x
  rw [two,current_sum,smul_neg,← neg_smul]
  exact square_cost hd hn hg hb hc i x

end Gleam
end Plaquette
