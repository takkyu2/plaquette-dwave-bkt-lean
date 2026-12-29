module

public import Plaquette.FabricSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Weighted real transverse probes in the molecular electronic representation. -/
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

def east (i : I) := (G.face i).op Crown.flat
def patch (f : I → ℝ) (s : Finset I) := ∑ i ∈ s, f i • G.east i
def pole [Fintype I] (f : I → ℝ) := G.patch f univ

open Crown in
theorem square_flat : flat*flat = (1/4:ℝ) • (1 : Sq Bool) := by
  ext i j
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Fintype.sum_bool,flat,up,down,
    Matrix.single_apply]

theorem east_tr (i : I) : (G.east i)ᵀ = G.east i := by
  rw [east,← (G.face i).tr,Crown.flat_tr]

theorem east_sq (i : I) : G.east i * G.east i = (1/4:ℝ) • G.gate i := by
  rw [east,← (G.face i).mul,square_flat,map_smul,G.face_gate]

theorem east_norm (i : I) : ‖G.east i‖ ≤ 1/2 := by
  have ht := gram_norm (G.east i)
  rw [G.east_tr,G.east_sq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at ht
  nlinarith only [short (G.gate_proj i),ht]

theorem east_gate (i : I) : G.east i * G.gate i = G.east i := by
  rw [← G.face_gate]
  exact (G.face i).right _
theorem gate_east (i : I) : G.gate i * G.east i = G.east i := by
  rw [← G.face_gate]
  exact (G.face i).left _

theorem on_east (i : I) : G.On {i} (G.east i) :=
  G.on_one i (column_even G.lvl Crown.flat)

theorem local_comm (i j : I) : Commute (G.localH i) (G.east j) := by
  by_cases h : i = j
  · subst j
    have hh : (G.localH i).IsSymm := (G.site i).sym (Mol.sym _ _ _)
    have he : G.east i * G.localH i = 0 := by
      rw [← G.east_gate i,Matrix.mul_assoc,show G.gate i * G.localH i = 0 from
        Duo.highOne _ (self_match _),mul_zero]
    have hr := congrArg Matrix.transpose he
    rw [transpose_mul,hh.eq,G.east_tr,transpose_zero] at hr
    exact hr.trans he.symm
  exact G.on_east j i (by simpa using h) _

variable (f : I → ℝ) (s : Finset I)
theorem patch_sym : (G.patch f s)ᵀ = G.patch f s := by
  simp only [patch,transpose_sum,transpose_smul,G.east_tr]

theorem patch_norm (hf : ∀ i, |f i| ≤ 1) : ‖G.patch f s‖ ≤ s.card * (1/2:ℝ) := by
  rw [patch]
  refine (norm_sum_le _ _).trans ?_
  have he (i : I) : ‖f i • G.east i‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hf i) (G.east_norm i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=s) (fun i _ => he i)

theorem on_patch : G.On s (G.patch f s) := by
  intro i hi B
  exact Commute.sum_right _ _ _ fun j hj =>
    (G.on_east j i (fun h => hi (mem_singleton.mp h ▸ hj)) B).smul_right _

theorem gate_patch (i : I) : Commute (G.gate i) (G.patch f s) := by
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  by_cases h : i = j
  · subst j; exact (G.gate_east i).trans (G.east_gate i).symm
  exact G.on_east j i (by simpa using h) _

theorem pair_patch (e : E) : Commute (G.P e) (G.patch f s) :=
  (G.gate_patch f s (G.left e)).mul_left (G.gate_patch f s (G.right e))

theorem initial_pole [Fintype I] : Commute G.initial (G.pole f) :=
  Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ => (G.local_comm i j).smul_right _


end Fabric
end Mol
end Plaquette
