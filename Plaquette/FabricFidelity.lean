module

public import Plaquette.FabricPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Removing both local projections at different endpoints, with a uniform cost per pair. -/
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

open Crown


variable {μ : Sq κ →ₗ[ℝ] ℝ} {u : ℝ}

theorem one_error (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) (i : I)
    {X : Sq κ} (hx : ‖X‖ ≤ 1) :
    |μ X - μ (G.gate i * X * G.gate i)| ≤ 2*u := by
  have hp : Real.sqrt (μ (1-G.gate i)) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc i⟩
  exact (h.tail_replace (G.gate_proj i) X).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) hx
      (norm_nonneg _) (by positivity)).trans (by rw [mul_one]))

theorem pair_error (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u) {i j : I} (he : i ≠ j) :
    |μ (G.typed i true * G.typed j false) - μ (G.clipped i true * G.clipped j false)| ≤ 4*u := by
  have ha := G.one_error h hu hc i ((product_le (G.typed_bound i true)
    (G.typed_bound j false)).trans (by norm_num))
  have hb := G.one_error h hu hc j ((product_le (G.clip_bound i true)
    (G.typed_bound j false)).trans (by norm_num))
  have hz : Commute (G.typed j false) (G.gate i) := G.typed_comm he.symm false _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (G.typed j false),hz.eq,
    ← Matrix.mul_assoc,← clipped] at ha
  rw [← Matrix.mul_assoc,(G.clip_comm he true).symm.eq,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (G.gate j),← clipped] at hb
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

variable {K : Sq κ} [Fintype I]

theorem fidelity (h : Law (Gibbs.avg K)) (hu : 0 ≤ u) (hc : G.Cold (Gibbs.avg K) u)
    (s : Commute K G.tally) {i j : I} (he : i ≠ j) :
    |Gibbs.avg K (G.typed i true * (G.typed j true)ᵀ) -
      2*m0 G.lvl^2 * Gibbs.avg K (G.east i * G.east j)| ≤ 4*u := by
  rw [← G.typed_tr,← G.clip_pair h s he]
  exact G.pair_error h hu hc he

end Fabric
end Mol
end Plaquette
