module

public import Plaquette.SevenFit
public import Plaquette.PairDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A variational eigenvector with six electrons and its exact eight-electron partner. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

def select (n : ℝ) : Op Orb := diagonal (fun i => if total i = n then 1 else 0)

variable {A : Op Orb} {x y : Vec} {r s : ℝ}

theorem selected (e : diagonal total *ᵥ x = r • x) : select r *ᵥ x = x := by
  funext i
  have a := congrFun e i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at a
  rw [select,mulVec_diagonal]
  by_cases h : x i = 0
  · simp [h]
  simp [mul_right_cancel₀ h a]

theorem unselect (e : select r *ᵥ x = x) : diagonal total *ᵥ x = r • x := by
  funext i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  have a := congrFun e i
  rw [select,mulVec_diagonal] at a
  split at a
  · next h => rw [h]
  · rw [zero_mul] at a
    rw [← a,mul_zero,mul_zero]

theorem commute (L : Shift total A 0) (n : ℝ) :
    A * select n = select n * A := by
  ext i j
  rw [select,mul_diagonal,diagonal_mul]
  by_cases g : A i j = 0
  · rw [g,zero_mul,mul_zero]
  rw [sub_eq_zero.mp (L i j g),mul_comm]

structure Ground (A : Op Orb) (v : Vec) (n E : ℝ) : Prop where
  unit : v ⬝ᵥ v = 1
  eigen : A *ᵥ v = E • v
  charge : diagonal total *ᵥ v = n • v
  upper : E ≤ -12.48866

theorem obtain_mode (a : A.IsSymm) (L : Shift total A 0) (t : Fit A x r) :
    ∃ (v : Vec) (E : ℝ), Ground A v r E := by
  let B := -(A * select r)
  have bs : B.IsSymm := by
    unfold B
    rw [IsSymm,transpose_neg,transpose_mul,a.eq]
    have u : (select r)ᵀ = select r := diagonal_transpose _
    rw [u,commute L]
  have v : 12.48866 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
    unfold B
    rw [neg_mulVec,← mulVec_mulVec,selected t.charge,dotProduct_neg]
    linarith only [t.rayleigh]
  obtain ⟨e,w,he,hw,hk⟩ := Lattice.large_mode bs x t.pos v
  have eq : select r * B = B := by
    have z : select r * select r = select r := by
      rw [select,diagonal_mul_diagonal]
      congr 1; funext i; split <;> simp
    unfold B
    rw [mul_neg,← Matrix.mul_assoc,← commute L,Matrix.mul_assoc,z]
  have u := congrArg (fun q => select r *ᵥ q) hk
  change select r *ᵥ (B *ᵥ w) = select r *ᵥ (e • w) at u
  rw [mulVec_mulVec,eq,hk,mulVec_smul] at u
  have z : select r *ᵥ w = w := by
    funext i
    have g := congrFun u.symm i
    simp only [Pi.smul_apply,smul_eq_mul] at g
    exact mul_left_cancel₀ (show e ≠ 0 by linarith) g
  refine ⟨w,-e,hw,?_,unselect z,by linarith⟩
  unfold B at hk
  rw [neg_mulVec,← mulVec_mulVec,z] at hk
  rw [neg_smul,← hk,neg_neg]

variable {U d μ t α E : ℝ}

theorem partners (p : Region U d μ t α) :
    ∃ (v w : Vec) (E : ℝ),
      Ground (h U d μ t α) v 6 E ∧ Ground (h U d μ t α) w 8 E := by
  obtain ⟨v,e,g⟩ := obtain_mode (h_symm ..) (total_shift U d μ t α) (Trial.fitSix p)
  refine ⟨v,particleHole.pull v,e,g,?_,?_,?_,g.upper⟩
  · rw [Signed.pull_dot,g.unit]
  · apply particleHole.pull_mode
    rw [ph,g.eigen]
  · apply particleHole.pull_mode
    rw [ph_total,sub_mulVec,smul_mulVec,one_mulVec,g.charge,← sub_smul]
    norm_num

theorem at_charge {i : Fock Orb} (q : diagonal total *ᵥ x = r • x)
    (z : x i ≠ 0) : total i = r := by
  have a := congrFun q i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at a
  exact mul_right_cancel₀ z a

theorem charge_orth (u : diagonal total *ᵥ x = r • x) (v : diagonal total *ᵥ y = s • y)
    (ne : r ≠ s) : x ⬝ᵥ y = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases e : x i = 0
  · rw [e,zero_mul]
  by_cases g : y i = 0
  · rw [g,mul_zero]
  exact (ne ((at_charge u e).symm.trans (at_charge v g))).elim

end Seven
end Plaquette
