module

public import Plaquette.RiserFast
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Realification doubles the unnormalized sector mass, including for arbitrary complex link amplitudes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

theorem Gate.mass_eq (hp : Gate H P) (hh : H.IsHermitian) :
    eval H P = ↑(mass H P) := by
  obtain ⟨S,hs,he⟩ := root_op hh
  have hm : eval H P = ↑(Charge.hs (P*S)) := by
    rw [← hs_trace,conjTranspose_mul,hp.herm,hs,Matrix.mul_assoc,← Matrix.mul_assoc P,
      hp.sq,← Matrix.mul_assoc,trace_mul_cycle,he,eval_eq]
  rw [mass,hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs_nn _)]

variable [DecidableEq ι]

def rename (ι : Type) [DecidableEq ι] : Sector ι none ≃ Fock ι :=
  Equiv.subtypeUnivEquiv fun _ => Or.inl rfl

def copy (H : CM (Fock ι)) : CM (Sector ι none) :=
  H.submatrix (rename ι) (rename ι)

theorem copy_mul (H P : CM (Fock ι)) : copy (H*P) = copy H * copy P := by
  exact map_mul (Matrix.reindexAlgEquiv ℂ ℂ (rename ι).symm) H P

theorem copy_exp (H : CM (Fock ι)) : copy (exp H) = exp (copy H) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (rename ι).symm
  exact map_exp φ (φ.toLinearMap.continuous_of_finiteDimensional) H

theorem copy_trace (H : CM (Fock ι)) : (copy H).trace = H.trace :=
  Equiv.sum_comp (rename ι) (fun i => H i i)

def realH (H : CM (Fock ι)) := dbl (copy H)
theorem twice_mass {H : CM (Fock ι)} (hh : H.IsHermitian) (j : ℤ)
    (hp : Commute (pane ι j) H) :
    (exp (realH H) * realH (pane ι j)).trace = 2 * sector H j := by
  rw [realH,realH,← dbl_exp,← dbl_mul,dbl_trace,← copy_exp,← copy_mul,copy_trace,
    ← eval_eq,(gate hp).mass_eq hh,Complex.ofReal_re,sector]

end Ladder
end Charge
end Plaquette
