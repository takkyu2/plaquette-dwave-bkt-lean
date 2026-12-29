module

public import Plaquette.Densities
public import Plaquette.JointEnergy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Evaluated density and transition matrices on the crossing levels. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def pitchS (l : Levels) := 2*(l.a+l.c)
def pitchB (l : Levels) := 3*l.p+l.r
def longS (l : Levels) := 2*(1+l.a*l.c)
def linkT (l : Levels) := -3*l.p^2-6*l.p*l.r-8+l.r^2

theorem valsD (l : Levels) (i j : Orb) :
    ((C i)ᵀ *ᵥ sVec l) ⬝ᵥ ((C j)ᵀ *ᵥ sVec l) =
      stripe (sLen l) (pitchS l) (longS l) i j := by
  have h := densities_eq sD_ok l.a l.c l.a l.c i j
  rw [triEval_stripe,probe,one_mulVec] at h
  simp [act1,-mulVec_mulVec] at h
  rw [sVec,h]
  congr 1 <;> norm_num [triEval,sd0,sd1,sd2,sLen,ns,pitchS,longS] <;> ring

theorem valsA (l : Levels) (i j : Orb) :
    (C i *ᵥ sVec l) ⬝ᵥ (C j *ᵥ sVec l) =
      stripe (3*sLen l) (-pitchS l) (-longS l) i j := by
  have h := densities_eq sA_ok l.a l.c l.a l.c i j
  rw [triEval_stripe,probe,one_mulVec] at h
  simp [act1,-mulVec_mulVec] at h
  rw [sVec,h]
  congr 1 <;> norm_num [triEval,sd0,sd1,sd2,sLen,ns,pitchS,longS] <;> ring

theorem valbD (l : Levels) (i j : Orb) :
    ((C i)ᵀ *ᵥ bVec l) ⬝ᵥ ((C j)ᵀ *ᵥ bVec l) =
      stripe (2*bLen l) (2*pitchB l) (0) i j := by
  have h := densities_eq bD_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe,one_mulVec] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,bd0,bd1,bLen,nb,pitchB] <;> ring

theorem valbA (l : Levels) (i j : Orb) :
    (C i *ᵥ bVec l) ⬝ᵥ (C j *ᵥ bVec l) =
      stripe (2*bLen l) (-(2*pitchB l)) (0) i j := by
  have h := densities_eq bA_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe,one_mulVec] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,bd0,bd1,bLen,nb,pitchB] <;> ring

theorem valtD (l : Levels) (i j : Orb) :
    ((C i)ᵀ *ᵥ bVec l) ⬝ᵥ (unitEdges.mat *ᵥ ((C j)ᵀ *ᵥ bVec l)) =
      stripe (-12*pitchB l) (linkT l) (4*pitchB l) i j := by
  have h := densities_eq tD_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,t0,t1,t2,pitchB,linkT] <;> ring

theorem valtA (l : Levels) (i j : Orb) :
    (C i *ᵥ bVec l) ⬝ᵥ (unitEdges.mat *ᵥ (C j *ᵥ bVec l)) =
      stripe (-12*pitchB l) (-linkT l) (4*pitchB l) i j := by
  have h := densities_eq tA_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,t0,t1,t2,pitchB,linkT] <;> ring

theorem valdD (l : Levels) (i j : Orb) :
    ((C i)ᵀ *ᵥ bVec l) ⬝ᵥ (diagEdges.mat *ᵥ ((C j)ᵀ *ᵥ bVec l)) =
      stripe (0) (2*pitchB l) (2*bLen l) i j := by
  have h := densities_eq dD_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,bd0,bd1,bLen,nb,pitchB] <;> ring

theorem valdA (l : Levels) (i j : Orb) :
    (C i *ᵥ bVec l) ⬝ᵥ (diagEdges.mat *ᵥ (C j *ᵥ bVec l)) =
      stripe (0) (2*pitchB l) (-(2*bLen l)) i j := by
  have h := densities_eq dA_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,bd0,bd1,bLen,nb,pitchB] <;> ring

theorem valuD (l : Levels) (i j : Orb) :
    ((C i)ᵀ *ᵥ bVec l) ⬝ᵥ (doubles.mat *ᵥ ((C j)ᵀ *ᵥ bVec l)) =
      stripe (4+2*l.r^2) (2*l.r) (-2) i j := by
  have h := densities_eq uD_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,ud0,ud1,ud2] <;> ring

theorem valuA (l : Levels) (i j : Orb) :
    (C i *ᵥ bVec l) ⬝ᵥ (doubles.mat *ᵥ (C j *ᵥ bVec l)) =
      stripe (6*l.p^2+12+4*l.r^2) (-6*l.p-4*l.r) (-2) i j := by
  have h := densities_eq uA_ok l.p l.r l.p l.r i j
  rw [triEval_stripe,probe] at h
  simp [act1,-mulVec_mulVec] at h
  rw [bVec,h]
  congr 1 <;> norm_num [triEval,ua0,ua1,ud2] <;> ring

theorem valM (l : Levels) (i j : Orb) :
    (C i *ᵥ sVec l) ⬝ᵥ ((C j)ᵀ *ᵥ bVec l) = (pattern i j:ℝ) * amp l := by
  have h := densities_eq m_ok l.a l.c l.p l.r i j
  rw [probe,one_mulVec] at h
  simp [act1,-mulVec_mulVec] at h
  rw [sVec,bVec,h]
  norm_num [pairing,triEval,amp]
  ring

theorem signed_product (z : ℝ) :
    ∑ i, ∑ j, ((pattern j i:ℝ) * z) * ((pattern i j:ℝ) * z) = -16*z^2 := by
  norm_num [pattern,Fin.sum_univ_succ]
  ring

end Local
end Plaquette
