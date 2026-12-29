module

public import Plaquette.OpticLeaf
public import Plaquette.ScanPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The two time orders in any molecular orientation give the same real exchange amplitude. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Surface (pairBody)
open Seven.Prism (F orbitalAt ε)
open Mol.Cellar (floorOp)
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def duet (k b : Bool) : Channel := (orbitalAt b k,b)
def twig (j q b : Bool) := arm (orbitalAt b j) b q
def sprig (L : Rep κ) (q k b : Bool) := field L (duet k b) q

theorem sprig_eq (L : Rep κ) (q k : Bool) :
    sprig L q k = twig (orbitalAt L.side k) q := by
  funext b
  simp only [sprig,field,duet,twig]
  cases b <;> cases L.side <;> rfl

theorem sprig_tr (L : Rep κ) (q k b : Bool) :
    (sprig L q k b)ᵀ = sprig L (!q) k b := arm_tr ..

variable (l : Levels) (t : ℝ)

theorem twig_plus (j : Bool) :
    Mol.low l * pairBody (twig j false) (wait l t) * Mol.low l =
      (2 * shape l t) • (floorOp l).op Crown.up := by
  have he : pairBody (twig j false) (wait l t) = line l t (!j) true - line l t j false := by
    simp [pairBody,twig,arm,orbitalAt,line]
  rw [he,mul_sub,sub_mul,line_low,line_low,← sub_smul]
  congr 1
  cases j <;> norm_num [ε,shape] <;> ring

theorem body_tr {ι : Type} [Fintype ι] (f : Bool → Sq ι) (W : Sq ι) :
    (pairBody f W)ᵀ = -pairBody (fun b => (f b)ᵀ) Wᵀ := by
  simp only [pairBody,transpose_sub,transpose_mul,Matrix.mul_assoc,neg_sub]

theorem twig_minus (j : Bool) :
    Mol.low l * pairBody (twig j true) (wait l t) * Mol.low l =
      (-(2 * shape l t)) • (floorOp l).op Crown.down := by
  have ht := congrArg Matrix.transpose (twig_plus l t j)
  have hq : (fun b => (twig j false b)ᵀ) = twig j true := by
    funext b; exact arm_tr ..
  rw [transpose_mul,transpose_mul,body_tr,hq,(wait_function l t).symm.eq,
    (low_proj _).symm.eq,transpose_smul,← Plaquette.Cellar.Corner.tr,
    Crown.up_tr,← Matrix.mul_assoc,mul_neg,neg_mul] at ht
  rw [neg_smul,← ht,neg_neg]

theorem sprig_low (L : Rep κ) (q k : Bool) :
    Mol.low l * pairBody (sprig L q k) (wait l t) * Mol.low l =
      (polarity q * (2 * shape l t)) • (floorOp l).op (Crown.ladder (!q)) := by
  rw [sprig_eq]
  cases q
  · rw [twig_plus];simp [polarity,Crown.ladder]
  rw [twig_minus];simp [polarity,Crown.ladder]

end Optic
end Mol
end Plaquette
