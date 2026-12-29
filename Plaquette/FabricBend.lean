module

public import Plaquette.FabricPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Locality of commutators with a transverse field and its linear correction. -/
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

variable [Fintype I] {G} {s : Finset I} {B : Sq κ}

theorem On.local_pole (hb : G.On s B) (f : I → ℝ) :
    lie B (G.pole f) = lie B (G.patch f s) := by
  rw [pole,patch,patch,lie_last,lie_last]
  exact (sum_subset (subset_univ _) fun i _ h =>
    lie_eq_zero ((hb i h _).smul_left _).symm).symm

theorem On.pole_local (hb : G.On s B) (f : I → ℝ) :
    lie (G.pole f) B = lie (G.patch f s) B := by
  rw [lie_flip,hb.local_pole,lie_flip B,neg_neg]

theorem On.inner_pole (hb : G.On s B) (f : I → ℝ) :
    G.On s (lie B (G.pole f)) := by
  rw [hb.local_pole]
  exact (hb.mul (G.on_patch f s)).minus ((G.on_patch f s).mul hb)

theorem On.outer_pole (hb : G.On s B) (f : I → ℝ) :
    G.On s (lie (G.pole f) B) := by
  rw [hb.pole_local]
  exact ((G.on_patch f s).mul hb).minus (hb.mul (G.on_patch f s))

theorem On.pole_norm (hb : G.On s B) {f : I → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    ‖lie (G.pole f) B‖ ≤ (s.card : ℝ)*‖B‖ := by
  rw [hb.pole_local]
  exact (bracket_norm (G.patch_norm f s hf) le_rfl).trans_eq (by ring)

theorem On.inner_norm (hb : G.On s B) {f : I → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    ‖lie B (G.pole f)‖ ≤ (s.card : ℝ)*‖B‖ := by
  rw [lie_flip,norm_neg]
  exact hb.pole_norm hf

variable (G)
def pushEdge (f : I → ℝ) (e : E) := lie (G.S e) (G.pole f)
def bend (f : I → ℝ) := lie G.rotation (G.pole f)
def probe (f : I → ℝ) (g : ℝ) := G.pole f - g • G.bend f

theorem bend_sym (f : I → ℝ) : (G.bend f)ᵀ = G.bend f := by
  rw [bend,lie_tr,G.rotation_skew,lie_neg,pole,G.patch_sym,neg_neg]

theorem probe_sym (f : I → ℝ) (g : ℝ) : (G.probe f g)ᵀ = G.probe f g := by
  rw [probe,transpose_sub,transpose_smul,G.bend_sym,pole,G.patch_sym]

theorem on_push (f : I → ℝ) (e : E) : G.On (G.ends e) (G.pushEdge f e) :=
  (G.on_S e).inner_pole f

theorem push_norm {f : I → ℝ} (hf : ∀ i, |f i| ≤ 1) (e : E) :
    ‖G.pushEdge f e‖ ≤ 3200 := by
  apply ((G.on_S e).inner_norm hf).trans
  rw [G.ends_card]; norm_num; linarith only [G.S_norm e]

theorem bend_sum (f : I → ℝ) : G.bend f = ∑ e, G.pushEdge f e := by
  rw [bend,rotation,lie_first]; rfl

omit [Fintype I] in
theorem patch_X (f : I → ℝ) (e : E) : G.patch f (G.ends e) * G.X e = 0 := by
  rw [patch,Matrix.sum_mul]
  apply sum_eq_zero
  intro i hi
  rw [Matrix.smul_mul,← G.east_gate i,Matrix.mul_assoc,G.from_end hi,mul_zero,smul_zero]

variable {G}

theorem On.push_comm (hb : G.On s B) (f : I → ℝ) {e : E} (he : e ∉ G.touch s) :
    Commute (G.pushEdge f e) B := by
  have hh : Commute (G.patch f (G.ends e)) B := by
    apply Commute.sum_left
    intro i hi
    have hi' : i ∉ s := by
      rw [in_touch,not_or] at he
      rcases (G.at_end _ _).mp hi with rfl|rfl
      · exact he.1
      · exact he.2
    exact (hb i hi' _).smul_left _
  rw [pushEdge,(G.on_S e).local_pole]
  exact ((hb.commute he).mul_left hh).sub_left (hh.mul_left (hb.commute he))

theorem On.bend_local (hb : G.On s B) (f : I → ℝ) :
    lie (G.bend f) B = ∑ e ∈ G.touch s, lie (G.pushEdge f e) B := by
  rw [bend_sum,lie_first]
  exact (sum_subset (subset_univ _) fun _ _ he => lie_eq_zero (hb.push_comm f he)).symm

theorem On.bend_norm [DecidableEq E] (hb : G.On s B) {f : I → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    ‖lie (G.bend f) B‖ ≤ (s.card : ℝ) * 448000 * ‖B‖ := by
  rw [hb.bend_local]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => bracket_norm (G.push_norm hf e)
    (le_refl ‖B‖)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch s).card:ℝ) ≤ s.card * 70 := by exact_mod_cast G.touch_cap s
  linarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg B)]


end Fabric
end Mol
end Plaquette
