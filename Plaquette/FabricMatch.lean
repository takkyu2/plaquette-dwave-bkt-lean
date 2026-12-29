module

public import Plaquette.FabricBend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Compression of a two-step frequency moment. Only repeated edges can survive. -/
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

variable [Fintype I] (p : I → ℝ)
def coupling (e : E) (B : Sq κ) := lie (G.pole p) (lie B (G.pushEdge p e))
def cost (e : E) := lie (G.pole p) (lie (G.pole p) (G.W e))

omit [Fintype I] in
theorem on_W (e : E) : G.On (G.ends e) (G.W e) := by
  rw [← G.PTX]
  exact ((G.on_P e).mul (G.on_T e)).mul (G.on_X e)

theorem cost_local (e : E) :
    G.cost p e = lie (G.patch p (G.ends e)) (lie (G.patch p (G.ends e)) (G.W e)) := by
  rw [cost,((G.on_W e).outer_pole p).pole_local,(G.on_W e).pole_local p]

theorem within_coupling (e : E) :
    G.P e * G.coupling p e (G.T e) * G.P e = -G.cost p e := by
  have hw := matched_entry (G.P_proj e).symm.eq (G.patch_sym p (G.ends e))
    (G.T_sym e).eq (G.W_sym e).eq (G.S_skew e) (G.pair_patch _ _ e) (G.patch_X p e)
    (G.SP e) (G.PTX e)
  have hc : Commute (G.P e) (G.pole p) := G.pair_patch _ _ _
  rw [coupling,lie_clip hc,pushEdge,(G.on_S e).local_pole,hw,
    ← (G.on_W e).local_pole p,lie_flip (G.W e),neg_lie,cost]

theorem past_coupling {e f : E} (hf : f ≠ e) :
    ∃ i, G.gate i * G.coupling p e (G.T f) * G.gate i = 0 := by
  obtain ⟨i,hi,hi'⟩ := G.lone hf
  have h0 : G.gate i * G.T f * G.gate i = 0 := by
    rcases (G.at_end f i).mp hi with rfl|rfl
    · exact G.clear_left _
    · exact G.clear_right _
  have he : Commute (G.gate i) (G.pushEdge p e) := G.on_push p e i hi' _
  have hc : Commute (G.gate i) (G.pole p) := G.gate_patch _ _ _
  refine ⟨i,?_⟩
  rw [coupling,lie_clip hc,lie_clip' he,h0,zero_lie,lie_zero]

variable {G p} {B : Sq κ} {u : ℝ} {μ : Sq κ →ₗ[ℝ] ℝ}

omit [Fintype I] in
theorem pair_card (e f : E) : ((G.ends e ∪ G.ends f).card:ℝ) ≤ 4 := by
  exact_mod_cast (card_union_le (G.ends e) (G.ends f)).trans (by simp)

theorem coupling_norm (hp : ∀ i, |p i| ≤ 1) (e f : E) (hb : G.On (G.ends f) B) :
    ‖G.coupling p e B‖ ≤ 25600*‖B‖ := by
  apply ((hb.bracket (G.on_push p e)).pole_norm hp).trans
  exact (mul_le_mul (pair_card _ _) (bracket_norm le_rfl (G.push_norm hp e))
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem matched_error (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u)
    (hp : ∀ i, |p i| ≤ 1) (e : E) :
    |μ (G.coupling p e (G.T e)) + μ (G.cost p e)| ≤ 4000000*u := by
  have ht := h.tail_replace (G.P_proj e) (G.coupling p e (G.T e))
  rw [G.within_coupling,map_neg,sub_neg_eq_add] at ht
  have he : ‖G.coupling p e (G.T e)‖ ≤ 1000000 :=
    (coupling_norm hp _ _ (G.on_T e)).trans (by linarith only [G.T_norm e])
  exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e)
    (by norm_num : (0:ℝ) ≤ 2)) he (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem different_error (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u)
    (hp : ∀ i, |p i| ≤ 1) {e f : E} (he : f ≠ e) :
    |μ (G.coupling p e (G.T f))| ≤ 2000000*u := by
  obtain ⟨i,hi⟩ := G.past_coupling p he
  have ht : ‖G.coupling p e (G.T f)‖ ≤ 1000000 :=
    (coupling_norm hp _ _ (G.on_T f)).trans (by linarith only [G.T_norm f])
  have hl : Real.sqrt (μ (1-G.gate i)) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc i⟩
  exact (h.tail_miss (G.gate_proj i) hi).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 2)) ht (norm_nonneg _) (by positivity)).trans_eq (by ring))


end Fabric
end Mol
end Plaquette
