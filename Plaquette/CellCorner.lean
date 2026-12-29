module

public import Plaquette.CellTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real matrix corners. No basis for the complement is required. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Corner (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  op : Sq ι →ₗ[ℝ] Sq κ
  mul : ∀ A B, op (A*B) = op A*op B
  tr : ∀ A, op Aᵀ = (op A)ᵀ

namespace Corner
variable (E : Corner ι κ)

def P := E.op 1

theorem left (A : Sq ι) : E.P * E.op A = E.op A := by rw [P,← E.mul,one_mul]

theorem right (A : Sq ι) : E.op A * E.P = E.op A := by rw [P,← E.mul,mul_one]

theorem proj : Projection E.P where
  symm := by rw [IsSymm,P,← E.tr,transpose_one]
  idem := E.left _

theorem preserves [Nonempty ι] (h : E.P.trace = Fintype.card ι) (A : Sq ι) :
    (E.op A).trace = A.trace := by
  have ht := tracial E.mul (Y:=1) (fun _ => Commute.one_left _) A
  change (E.op 1).trace = _ at h
  rw [mul_one,mul_one,h,mul_comm A.trace] at ht
  exact mul_left_cancel₀ (by positivity : (Fintype.card ι:ℝ) ≠ 0) ht

theorem norm (X : Sq ι) : ‖E.op X‖ ≤ ‖X‖ := by
  by_contra! hx
  have hp : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (fun hu => by
    rw [norm_eq_zero.mp hu.symm,map_zero] at hx;simp at hx)
  let L := E.op.toContinuousLinearMap
  let k := ‖E.op X‖/‖X‖
  have hk : 1 < k := (one_lt_div hp).mpr hx
  have hh (j : ℕ) : ∃ Y, 0 < ‖Y‖ ∧ k^(j+1)*‖Y‖ ≤ ‖E.op Y‖ := by
    induction j with
    | zero => exact ⟨X,hp,by simp [k,hp.ne']⟩
    | succ j ih =>
      obtain ⟨Y,hy,he⟩ := ih
      refine ⟨Yᵀ*Y,by rw [gram_norm];positivity,?_⟩
      rw [E.mul,E.tr,gram_norm,gram_norm]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.le (by omega)) (sq_nonneg _)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ‖L‖ hk
  obtain ⟨Y,hy,he⟩ := hh j
  exact (hj.trans_le (pow_le_pow_right₀ hk.le (Nat.le_succ j))).not_ge
    ((mul_le_mul_iff_left₀ hy).mp (he.trans (L.le_opNorm Y)))

end Corner

end Cellar
end Plaquette
