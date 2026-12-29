module

public import Plaquette.MolCellGap
public import Plaquette.HalfDebit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Lowering an arbitrary excited molecule to its six-electron ground state. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def amplified (f : Amplify ι κ) (X : Rep ι) : Rep κ where
  side := X.side
  atSite := f.op.comp X.atSite
  tr := by intro A;rw [AlgHom.comp_apply,X.tr,f.adj,AlgHom.comp_apply]

def drop (l : Levels) (i : Fock Orb) : Op Orb :=
  vecMulVec (sUnit l) (Pi.single i 1) * high l

theorem Matches.drop_zero {l : Levels} {U d : ℝ} (h : Matches l U d) (i : Fock Orb) :
    base l U d * drop l i = 0 := by
  rw [drop,← mul_assoc,mul_vecMulVec,h.s_zero]
  simp

theorem drop_sq (l : Levels) (i : Fock Orb) :
    (drop l i)ᵀ * drop l i = high l * Matrix.single i i 1 * high l := by
  have he : vecMulVec (Pi.single i (1:ℝ)) (Pi.single i (1:ℝ)) = Matrix.single i i 1 := by
    ext j k
    by_cases e : i = j <;> by_cases f : i = k <;>
      simp [vecMulVec_apply,Matrix.single_apply,Pi.single_apply,e,f,eq_comm]
  rw [drop,transpose_mul,transpose_vecMulVec,(high_proj l).symm.eq,← mul_assoc,
    mul_assoc (high l),vecMulVec_mul_vecMulVec,l.data.u.six.unit,one_smul,he]

theorem drop_all (l : Levels) : ∑ i, (drop l i)ᵀ * drop l i = high l := by
  simp only [drop_sq,← Finset.sum_mul,← Finset.mul_sum,Matrix.sum_single_one,mul_one,
    (high_proj l).idem]


theorem representation_gap {l : Levels} {U d : ℝ} (h : Matches l U d) (S : Rep κ)
    (x : κ → ℝ) :
    gap * (x ⬝ᵥ (S.atSite (high l) *ᵥ x)) ≤ x ⬝ᵥ (S.atSite (base l U d) *ᵥ x) := by
  have hh := (sym l U d).sub ((high_proj l).symm.smul gap)
  obtain ⟨T,ht⟩ := Plaquette.Cellar.root_sq hh (by
    intro y
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact sub_nonneg.mpr (high_gap h y))
  have t := congrArg S.atSite ht
  rw [map_sub,map_smul,map_mul,S.tr] at t
  have q : 0 ≤ x ⬝ᵥ ((S.atSite (base l U d) - gap • S.atSite (high l)) *ᵥ x) := by
    rw [t,gram_quad];exact quad_self _
  simpa only [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using q

end Mol
end Plaquette
