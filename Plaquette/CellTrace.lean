module

public import Plaquette.CrownBouquet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The tracial identity for any matrix block, including a non-unital one. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {R : Type} [Field R]

theorem trace_units (L : Matrix ι ι R →ₗ[R] R)
    (h : ∀ A B, L (A*B) = L (B*A)) (i j : ι) (r : R) :
    Fintype.card ι * L (single i j r) =
      (single i j r).trace * L 1 := by
  by_cases hij : i=j
  · subst j
    have he : ∀ l : ι, L (single i i r) = r * L (single l l 1) := by
      intro l
      have hh := h (single i l r) (single l i 1)
      rw [single_mul_single_same,mul_one,single_mul_single_same,one_mul] at hh
      rw [hh,← smul_eq_mul,← map_smul,smul_single,smul_eq_mul,mul_one]
    have hh := sum_congr (s₁:=univ) rfl (fun l _ => he l)
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,← map_sum,sum_single_one] at hh
    simpa using hh
  have hh := h (single i i 1) (single i j r)
  rw [single_mul_single_same,one_mul,single_mul_single_of_ne _ _ _ _ (Ne.symm hij),map_zero] at hh
  rw [hh,trace_single_eq_of_ne _ _ _ hij,zero_mul,mul_zero]

theorem trace_uniqueness (L : Matrix ι ι R →ₗ[R] R)
    (h : ∀ A B, L (A*B) = L (B*A)) (A : Matrix ι ι R) :
    Fintype.card ι * L A = A.trace * L 1 := by
  rw [matrix_eq_sum_single A]
  simp only [map_sum,trace_sum,Finset.mul_sum,Finset.sum_mul,trace_units L h]

theorem tracial {E : Matrix ι ι R →ₗ[R] Matrix κ κ R}
    (hm : ∀ A B, E (A*B) = E A*E B) {Y : Matrix κ κ R}
    (hc : ∀ A, Commute Y (E A)) (X : Matrix ι ι R) :
    Fintype.card ι * (E X * Y).trace = X.trace * (E 1 * Y).trace := by
  let L : Matrix ι ι R →ₗ[R] R := {
    toFun := fun A => (E A * Y).trace
    map_add' := by intros;simp only [map_add,add_mul,trace_add]
    map_smul' := by intros;simp only [map_smul,Matrix.smul_mul,trace_smul,RingHom.id_apply] }
  refine trace_uniqueness L ?_ X
  intro A B
  change (E (A*B) * Y).trace = (E (B*A)*Y).trace
  rw [hm,hm,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,(hc A).eq,Matrix.mul_assoc]

end Cellar
end Plaquette
