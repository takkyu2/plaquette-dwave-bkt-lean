module

public import Plaquette.MatVals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closed formulas for the norms and for the first energy moment
of the four-four hopping source. No spectral truncation enters here. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

theorem ss_norm (l : Levels) :
    br (srcSS l) (srcSS l) = 3 - (2*(pitchS l)^2 + (longS l)^2) / (sLen l)^2 := by
  have hs := sLen_pos l
  rw [srcSS,sUnit,source_smul,scalar_square,square_factor _ _ hs hs,dir_norm (countS l)]
  simp only [duet_norm,valsD,valsA,stripe_product]
  field_simp
  ring

theorem bb_norm (l : Levels) :
    br (srcBB l) (srcBB l) = 4 - 8*(pitchB l)^2 / (bLen l)^2 := by
  have hb := bLen_pos l
  rw [srcBB,bUnit,source_smul,scalar_square,square_factor _ _ hb hb,dir_norm (countB l)]
  simp only [duet_norm,valbD,valbA,stripe_product]
  field_simp
  ring

theorem sb_norm (l : Levels) :
    br (srcSB l) (srcSB l) = 4 - 4*pitchS l*pitchB l / (sLen l*bLen l) := by
  have hs := sLen_pos l
  have hb := bLen_pos l
  rw [srcSB,sUnit,bUnit,source_smul,scalar_square,square_factor _ _ hs hb,dir_norm (countS l)]
  simp only [duet_norm,valsD,valsA,valbD,valbA,stripe_product]
  field_simp
  ring

theorem sb_flip (l : Levels) :
    br (srcSB l) (srcSB l)ᵀ = -(amp l)^2 / (sLen l*bLen l) := by
  have hs := sLen_pos l
  have hb := bLen_pos l
  rw [srcSB,sUnit,bUnit,source_smul,transpose_smul,br_smul,smul_br,
    ← mul_assoc,← sq,square_factor _ _ hs hb,dir_cross,duet_cross]
  simp only [valM,signed_product]
  ring

theorem anti_norm (l : Levels) :
    br (antiSrc l) (antiSrc l)/2 =
      4 - ((pitchB l)^2 + 6*pitchB l*pitchS l + (pitchS l)^2) / (sLen l*bLen l) := by
  have e : amp l = pitchS l + pitchB l := by unfold amp pitchS pitchB; ring
  rw [antiSrc,br_add,add_br,add_br,br_swap,br_comm (srcSB l)ᵀ,sb_flip,sb_norm,e]
  ring

def bbT (p r : ℝ) := -2*(3*p+r)*(15*p^2 - 6*p*r + 7*r^2 + 16)
def bbU (p r : ℝ) := 9*p^4 + 12*p^2*r^2 + 18*p^2 - 24*p*r + 3*r^4 + 14*r^2 + 32

theorem bb_T (l : Levels) :
    br (duet (bVec l) (bVec l)) (joint unitEdges.mat (duet (bVec l) (bVec l))) =
      32 * bbT l.p l.r := by
  simp only [duet_energy,valtD,valtA,valbD,valbA,stripe_product]
  unfold bbT linkT bLen nb pitchB
  ring

theorem bb_D (l : Levels) :
    br (duet (bVec l) (bVec l)) (joint diagEdges.mat (duet (bVec l) (bVec l))) = 0 := by
  simp only [duet_energy,valdD,valdA,valbD,valbA,stripe_product]
  ring

theorem bb_U (l : Levels) :
    br (duet (bVec l) (bVec l)) (joint doubles.mat (duet (bVec l) (bVec l))) =
      32 * bbU l.p l.r := by
  simp only [duet_energy,valuD,valuA,valbD,valbA,stripe_product]
  unfold bbU bLen nb pitchB
  ring

theorem bb_bare (l : Levels) (U d : ℝ) :
    br (srcBB l) (joint (bare U d) (srcBB l)) =
      4*(bbT l.p l.r+U*bbU l.p l.r) / (bLen l)^2 := by
  have hb := bLen_pos l
  rw [srcBB,bUnit,source_smul,scalar_joint,square_factor _ _ hb hb,
    dir_energy (countB l),joint_bare,bb_T,bb_D,bb_U]
  field_simp
  ring

theorem Matches.bb_reduce {l : Levels} {U d : ℝ} (h : Matches l U d) :
    bbT l.p l.r + U * bbU l.p l.r + 2*l.Y*((bLen l)^2-2*(pitchB l)^2) =
      U*(3*l.p^2-l.r^2)*bLen l := by
  unfold bbT bbU bLen nb pitchB
  linear_combination
    6*(3*l.p^3+l.p*l.r^2+l.p-l.r)*h.b0 +
    2*(3*l.p^2-6*l.p*l.r+3*l.r^2+16)*h.b1 +
    2*(3*l.p^2*l.r-3*l.p+l.r^3+3*l.r)*h.b2

theorem Matches.bb_energy {l : Levels} {U d : ℝ} (h : Matches l U d) :
    br (srcBB l) (joint (base l U d) (srcBB l)) = 4*U*(3*l.p^2-l.r^2) / bLen l := by
  have hb := bLen_pos l
  rw [joint_bb,bb_bare,bb_norm]
  field_simp
  linarith [h.bb_reduce]

end Local
end Plaquette
