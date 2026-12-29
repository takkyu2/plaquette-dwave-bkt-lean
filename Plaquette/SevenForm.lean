module

public import Plaquette.SevenRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Removing both test penalties by restricting to the common kernel of two coordinates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

theorem rep_symm : repulsion.mat.IsSymm := by
  rw [repulsion_eq,IsSymm,transpose_sum]
  apply sum_congr rfl
  intro i _
  simp [number,diagonal_mul_diagonal,diagonal_transpose]

theorem link_symm (i j : Fin 7) : (link i j).mat.IsSymm := by
  rw [link_eq,IsSymm,both,transpose_neg,transpose_add,transpose_transpose,add_comm]

theorem nSite_eq (i : Fin 7) : (nSite i).mat =
    number (slot i false) + number (slot i true) := by
  simp only [nSite,Rule.add,occAt_num]

theorem site_symm (i : Fin 7) : (nSite i).mat.IsSymm := by
  simp [IsSymm,nSite_eq,number,diagonal_transpose]

theorem h_symm (U d μ t α : ℝ) : (h U d μ t α).IsSymm := by
  simp only [IsSymm,h,arms,hub,diagonals,corners,auxiliary,Rule.add,Rule.times,
    transpose_add,transpose_smul,rep_symm.eq,(link_symm _ _).eq,(site_symm _).eq]

theorem read_dot (x y : Vec) : readV x ⬝ᵥ readV y = x ⬝ᵥ y :=
  equiv.sum_comp (fun i => x i * y i)

def unread (x : Word → ℝ) : Vec := fun i => x (equiv.symm i)
@[simp] theorem read_back (x : Word → ℝ) : readV (unread x) = x := by
  funext i
  change x (equiv.symm (equiv i)) = x i
  rw [Equiv.symm_apply_apply]

theorem read_mul (H : Op Orb) (x : Vec) :
    H.submatrix occ occ *ᵥ readV x = readV (H *ᵥ x) := by
  funext i
  exact equiv.sum_comp (fun j => H (occ i) j * x j)

def barrier : Sq Word := center.mat.submatrix occ occ +
  Matrix.diagonal (fun i => ((12477 + fine i : ℤ) : ℝ))

theorem barrier_symm : barrier.IsSymm := by
  have h : center.mat.IsSymm := by
    rw [center_eq,IsSymm,transpose_smul,(h_symm ..).eq]
  rw [IsSymm,barrier,transpose_add,diagonal_transpose]
  congr 1
  change center.matᵀ.submatrix occ occ = center.mat.submatrix occ occ
  rw [h.eq]

theorem barrier_action (x : Word → ℝ) (i : Word) :
    (barrier *ᵥ x) i = Sparse.run (rows i) x := by
  have g := read_mul center.mat (unread x)
  rw [read_back] at g
  rw [barrier,add_mulVec,g,Pi.add_apply,center.correct,read_back,rows,Sparse.run_cons]
  simp [mulVec,dotProduct,Matrix.diagonal_apply,add_comm]

def first : Word := ⟨14349,by decide⟩
def second : Word := ⟨2040,by decide⟩

theorem bound_of_audit (P : Forge.Table 16384) (ha : ∀ i, P.audit i (rows i) = true)
    (x : Vec) (a : readV x first = 0) (b : readV x second = 0) :
    -(12477/1000) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (h 2 (517/1000) 0 1 0 *ᵥ x) := by
  have k := (P.verified barrier rows ha barrier_action).nonneg
    (by rw [Fintype.card_fin]) barrier_symm (readV x)
  have q : Matrix.diagonal (fun i => ((12477 + fine i : ℤ) : ℝ)) *ᵥ readV x =
      (12477 : ℝ) • readV x := by
    funext i
    have f : (fine i : ℝ) * readV x i = 0 := by
      by_cases e : i = first
      · rw [e,a,mul_zero]
      by_cases g : i = second
      · rw [g,b,mul_zero]
      have p : i.val ≠ 14349 := fun h => e (Fin.ext h)
      have r : i.val ≠ 2040 := fun h => g (Fin.ext h)
      simp [fine,p,r]
    simp [mulVec,dotProduct,diagonal_apply,add_mul,f]
  rw [barrier,add_mulVec,read_mul,q,dotProduct_add,dotProduct_smul,read_dot,read_dot,
    center_eq,smul_mulVec,dotProduct_smul,smul_eq_mul,smul_eq_mul] at k
  linarith

end Seven
end Plaquette
