module

public import Plaquette.GleamSeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Molecular kinetic bound from the probability of a local excitation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.LightGauge
open Crystal Tensor Matrix NormedSpace Plaquette.Lattice
open scoped Plaquette.Seven
open Gleam (ramp)
open Crystal.Flow (length)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
variable {n d : ℕ} {g β ξ ζ : ℝ}

open scoped Matrix.Norms.L2Operator
variable (S : Solid n) (hd : 0 < d) (hg : 0 < g) (hb : 0 < β) (hc : 1 ≤ β*g^2)
include hd hg hb hc

theorem edge_cost (e : Link n d) :
    |Time.state (S.physical d g) β (Dimer.hop S.r S.ξ S.ζ e)| ≤ 660000000*g := by
  let G := (S.data hd).net
  let F := S.transfer hd
  have h := F.law g β
  have he : Real.sqrt (F.avg g β (G.exc (G.left e))) ≤ 10000000*g :=
    Real.sqrt_le_iff.mpr ⟨by positivity,(F.cold hg.le hb hc) (G.left e)⟩
  rw [← S.physical_avg hd]
  have hx := (h.tail_miss (G.gate_proj (G.left e)) (F.clear e)).trans
    (mul_le_mul_of_nonneg_left (F.hop_norm e) (by positivity))
  change |F.avg g β (F.hop e)| ≤ _
  change Real.sqrt (F.avg g β (1 - G.gate (G.left e))) ≤ _ at he
  linarith only [he,hx]

theorem cost (i : Fin n) (x : Grid n d) :
    Time.state (S.physical d g) β (links S d g i x + (links S d g i x)ᵀ) ≤ 4*10^9*g^2 := by
  have ht := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ =>
    (abs_le.mp (edge_cost S hd hg hb hc (.inr (i,x,j,k)))).1
  have he := forward_hop i x g S.ξ S.ζ S.r
  have hu := congrArg (Time.state (S.physical d g) β) he
  simp only [map_neg,map_smul,smul_eq_mul,map_sum] at hu
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul] at ht
  norm_num at ht hu
  unfold links
  rw [map_add]
  linarith only [hu,mul_le_mul_of_nonneg_left ht hg.le,sq_nonneg g]

open scoped Matrix.Norms.Operator in
theorem response (i : Fin n) (b : Cycle d) :
    Mirror.response β (twistZ (S.physical d g) i b g S.ξ S.ζ β) ≤
      10^9*g^2*length d^(n-2) := by
  have he : twistZ (S.physical d g) i b g S.ξ S.ζ β =
      fun t => (exp (β • Gleam.driven (interior S d g) (links S d g) i b t)).trace := by
    funext t
    rw [twistZ,molecular_phase,neg_smul,smul_neg,neg_neg]
  rw [he]
  apply Gleam.control (A:=links S d g) S.lower hb (still (ramp i b) S g)
    (fun j x => carry (ramp i b) j x g S.ξ S.ζ)
  · rw [all_links]
    exact (S.physical_sym hd g).neg
  intro x
  rw [all_links,smul_neg,← neg_smul]
  exact cost S hd hg hb hc i x

end Mol.Dimer.LightGauge
end Plaquette
