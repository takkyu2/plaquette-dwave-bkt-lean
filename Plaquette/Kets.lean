module

public import Plaquette.Overlap
public import Plaquette.Checked
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two unnormalized kets and their exact Gram and pair matrices. -/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Plaquette
namespace Local
open Sparse

def ket (v : Rw) : Vec := fun s => (coeff (equiv.symm s).val v : ℝ)

@[simp] theorem read_ket (v : Rw) (s : Word) : readV (ket v) s = (coeff s.val v : ℝ) := by
  change (coeff (equiv.symm (equiv s)).val v : ℝ) = _
  rw [Equiv.symm_apply_apply]

theorem ket_dot (v : Rw) (x : Vec) : ket v ⬝ᵥ x = run v (readV x) := by
  rw [dotProduct,← Equiv.sum_comp equiv (fun s => ket v s * x s),run_eq]
  exact sum_congr rfl fun s _ => congrArg (· * x (equiv s)) (read_ket v s)

theorem ket_step (v : Rw) (r : Rule) (x : Vec) :
    ket v ⬝ᵥ (r.mat *ᵥ x) = ket (subst v r.row) ⬝ᵥ x := by
  rw [ket_dot,ket_dot,Frame.run_step]

theorem ext_dot {x y : Vec} (h : ∀ z, x ⬝ᵥ z = y ⬝ᵥ z) : x = y := by
  funext s
  simpa only [dotProduct_single,mul_one] using h (Pi.single s 1)

theorem switch (A : Op Orb) (h : A.IsSymm) (v w : Vec) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h.eq]

def zdot (v w : Rw) : ℤ := (v.map (fun a => a.2 * coeff a.1.val w)).sum

theorem zdot_eq (v w : Rw) : ket v ⬝ᵥ ket w = (zdot v w : ℝ) := by
  rw [ket_dot]
  induction v with
  | nil => simp [zdot]
  | cons h v ih =>
    rcases h with ⟨i,z⟩
    rw [run_cons,read_ket,ih]
    simp [zdot]

def sc : Fin 3 → Rw := f18.cols
def bc : Fin 3 → Rw := f66.cols

def combine (v : Fin 3 → Rw) (a c : ℝ) : Vec :=
  a • ket (v 0) + ket (v 1) + c • ket (v 2)

def sVec (l : Levels) := combine sc l.a l.c
def bVec (l : Levels) := combine bc l.p l.r

def sUnit (l : Levels) := (Real.sqrt (4*sLen l))⁻¹ • sVec l
def bUnit (l : Levels) := (Real.sqrt (4*bLen l))⁻¹ • bVec l

def metric (v w : Fin 3 → Rw) (M : ZForm 3) : Bool :=
  allFin (fun i => allFin (fun j => decide (zdot (v i) (w j) = M i j)))

def pairLeft (v : Fin 3 → Rw) : Fin 3 → Rw := fun i => subst (v i) pair8.row

def gs : ZForm 3 := ![![4,0,0],![0,8,0],![0,0,4]]
def gb : ZForm 3 := ![![12,0,0],![0,16,0],![0,0,4]]
def pairMatrix : ZForm 3 := ![![0,24,0],![16,0,16],![0,8,0]]

theorem gramS : metric sc sc gs = true := by decide +kernel
theorem gramB : metric bc bc gb = true := by decide +kernel
theorem gramSB : metric sc bc 0 = true := by decide +kernel
theorem pairSS : metric (pairLeft sc) sc 0 = true := by decide +kernel
theorem pairSB : metric (pairLeft sc) bc 0 = true := by decide +kernel
theorem pairBS : metric (pairLeft bc) sc pairMatrix = true := by decide +kernel
theorem pairBB : metric (pairLeft bc) bc 0 = true := by decide +kernel

theorem gram {v w : Fin 3 → Rw} {M : ZForm 3} (h : metric v w M = true)
    (i j : Fin 3) : ket (v i) ⬝ᵥ ket (w j) = (M i j : ℝ) := by
  simp only [metric,allFin_eq,decide_eq_true_eq] at h
  rw [zdot_eq,h]

theorem gram_pair {v w : Fin 3 → Rw} {M : ZForm 3} (h : metric (pairLeft v) w M = true)
    (i j : Fin 3) : ket (v i) ⬝ᵥ (pair8.mat *ᵥ ket (w j)) = (M i j : ℝ) := by
  rw [ket_step]
  exact gram h i j

theorem s_norm (l : Levels) : sVec l ⬝ᵥ sVec l = 4*sLen l := by
  simp only [sVec,combine,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    gram gramS,smul_eq_mul]
  simp [sLen,ns,gs]
  ring

theorem b_norm (l : Levels) : bVec l ⬝ᵥ bVec l = 4*bLen l := by
  simp only [bVec,combine,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    gram gramB,smul_eq_mul]
  simp [bLen,nb,gb]
  ring

theorem s_normal (l : Levels) : sUnit l ⬝ᵥ sUnit l = 1 := by
  have hp := sLen_pos l
  rw [sUnit,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,s_norm,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem b_normal (l : Levels) : bUnit l ⬝ᵥ bUnit l = 1 := by
  have hp := bLen_pos l
  rw [bUnit,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,b_norm,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem sb_orth (l : Levels) : sUnit l ⬝ᵥ bUnit l = 0 := by
  simp [sUnit,bUnit,sVec,bVec,combine,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,gram gramSB]

theorem pair_values (l : Levels) :
    sUnit l ⬝ᵥ (pairD *ᵥ sUnit l) = 0 ∧ sUnit l ⬝ᵥ (pairD *ᵥ bUnit l) = 0 ∧
    bUnit l ⬝ᵥ (pairD *ᵥ sUnit l) = m0 l ∧ bUnit l ⬝ᵥ (pairD *ᵥ bUnit l) = 0 := by
  simp only [sUnit,bUnit,sVec,bVec,combine, pairD_eq,smul_mulVec, mulVec_add,mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,gram_pair pairSS,
    gram_pair pairSB,gram_pair pairBS,gram_pair pairBB,smul_eq_mul]
  simp [pairMatrix,m0,amp,div_eq_mul_inv]
  ring

def project (l : Levels) (x : Vec) :=
  (sUnit l ⬝ᵥ x) • sUnit l + (bUnit l ⬝ᵥ x) • bUnit l

theorem project_twice (l : Levels) (x : Vec) : project l (project l x) = project l x := by
  simp [project,dotProduct_add,dotProduct_smul,s_normal,b_normal,sb_orth,
    dotProduct_comm (bUnit l) (sUnit l)]

theorem compressed_d (l : Levels) (x : Vec) :
    project l (pairD *ᵥ project l x) = (m0 l * (sUnit l ⬝ᵥ x)) • bUnit l := by
  obtain ⟨a,b,c,d⟩ := pair_values l
  simp [project,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,a,b,c,d,mul_comm]

end Local
end Plaquette
