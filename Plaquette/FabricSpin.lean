module

public import Plaquette.FabricEnergy
public import Plaquette.CompassGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Separate the exchange constant exactly; its compression error is bounded by the two endpoint leakages. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Fabric
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Fabric κ I E)

abbrev face (i : I) := place (G.site i) G.lvl
def dir (e : E) := between (G.l e) (G.r e)
def j (e : E) := G.sign e * G.sign e * Jw G.lvl (G.dir e)
def z (e : E) := G.sign e * G.sign e * Zw G.lvl (G.dir e)
def c (e : E) := -(G.sign e * G.sign e) * offset G.lvl (G.dir e)
def spinBond (μ : Sq κ →ₗ[ℝ] ℝ) (e : E) :=
  G.j e / 2 * Stellar.xy μ (G.face (G.left e)) (G.face (G.right e)) -
  G.z e * Stellar.zz μ (G.face (G.left e)) (G.face (G.right e))
def spins (μ : Sq κ →ₗ[ℝ] ℝ) := ∑ e, G.spinBond μ e

theorem face_gate (i : I) : (G.face i).op 1 = G.gate i := Duo.placed_one _ _

theorem weight_eq (e : E) :
    G.W e = G.c e • G.P e +
      (G.j e / 2) • Stellar.lateral (G.face (G.left e)) (G.face (G.right e)) -
      G.z e • Stellar.long (G.face (G.left e)) (G.face (G.right e)) := by
  rw [W,Duo.link_eq]
  simp only [Duo.piece,Duo.placed_one,c,j,z,dir,P,Duo.bed2,Stellar.lateral,Stellar.long,face,l,r]
  module

theorem c_bound (e : E) : |G.c e| ≤ 180 := by
  rw [c,abs_mul,abs_neg,abs_mul]
  exact (mul_le_mul (mul_le_mul (G.amplitude e) (G.amplitude e) (abs_nonneg _) (by norm_num))
    (offset_cost _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

variable {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ}

theorem offset_error (h : Law μ) (hc : G.Cold μ u) (e : E) :
    |μ (G.W e) - (G.spinBond μ e + G.c e)| ≤ 360 * u^2 := by
  have he : μ (G.W e) - (G.spinBond μ e + G.c e) = -G.c e * μ (1-G.P e) := by
    simp only [G.weight_eq e,map_sub,map_add,map_smul,smul_eq_mul,spinBond,Stellar.xy,
      Stellar.zz,h.one]
    ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg (h.proj_le (G.P_proj e).compl).2]
  apply (mul_le_mul (G.c_bound e) ((G.q_pair h e).trans (add_le_add (hc _) (hc _)))
    (h.proj_le (G.P_proj e).compl).2 (by norm_num)).trans
  exact le_of_eq (by ring)

theorem spin_error (h : Law μ) (hc : G.Cold μ u) :
    |μ G.gain - (G.spins μ + ∑ e, G.c e)| ≤ (Fintype.card E:ℝ) * (360 * u^2) := by
  rw [gain,spins,map_sum,← sum_add_distrib,← sum_sub_distrib]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (abs_sum_le_sum_abs (fun e => μ (G.W e) - (G.spinBond μ e + G.c e)) univ).trans
      (sum_le_sum fun e _ => G.offset_error h hc e)

end Fabric
end Mol
end Plaquette
