module

public import Plaquette.RushCell
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The Hermitian Gibbs exponent of a twisted Hubbard crystal and its explicit uniform rate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

variable [Fintype I] [Fintype E] (c : Cell P I E) (β : ℝ) (w : Bond n → ℝ)

def rate := |β| * (innerRate c + outerRate c)
def field :=
  (↑(-β):ℂ) • ((∑ x : Site n, liftR (onsite c x)) +
    ∑ e, (phase (w e) • liftR (transfer c e) +
        phase (-w e) • liftR (transfer c e)ᵀ))

theorem field_load : Load basic (field c β w) (rate c β) := by
  rw [rate,← abs_neg β]
  exact ((at_cells c n).add (at_links c w)).real _

omit [Fintype ι] [DecidableEq ι] in
theorem real_adjoint (X : Op ι) : (liftR X)ᴴ = liftR Xᵀ := by ext;simp

theorem field_herm : (field c β w).IsHermitian := by
  have ht : ∀ x : Site n, (onsite c x).IsSymm := fun _ =>
    IsSymm.add (symm_sum _ _ (fun _ => siteTerm_symm _ _ _ _))
      (symm_sum _ _ (fun _ => both_symm _))
  have he (x : Site n) : (liftR (onsite c x))ᴴ = liftR (onsite c x) :=
    (real_adjoint _).trans (congrArg _ (ht x).eq)
  simp only [IsHermitian,field,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_add,conjTranspose_sum,he,real_adjoint,transpose_transpose]
  apply congrArg (_ • ·)
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [phase_neg,Complex.star_def,starRingEnd_self_apply,add_comm]

theorem field_fast : Fast (field c β w) basic (rate c β) :=
  ⟨basics _,field_herm ..,(field_load c β w).nn,(field_load c β w).speed,(field_load c β w).rate⟩

end Charge
end Plaquette
