module

public import Plaquette.Cone
public import Plaquette.LinkTrial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Quantitative two-square exchange, uniform in the two couplings. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def B22 (l : Levels) (U d : ℝ) := resol (sym l U d) (srcSS l) (srcSS l)
def B44 (l : Levels) (U d : ℝ) := resol (sym l U d) (srcBB l) (srcBB l)
def B24 (l : Levels) (U d : ℝ) := resol (sym l U d) (srcSB l) (srcSB l)
def Bminus (l : Levels) (U d : ℝ) := resol (sym l U d) (antiSrc l) (antiSrc l)/2
def Bplus (l : Levels) (U d : ℝ) := resol (sym l U d) (symSrc l) (symSrc l)/2

def J (l : Levels) (U d : ℝ) := Bplus l U d - Bminus l U d
def anis (l : Levels) (U d : ℝ) := 2*B24 l U d - B22 l U d - B44 l U d

theorem split_resol (l : Levels) (U d : ℝ) :
    Bminus l U d = B24 l U d + resol (sym l U d) (srcSB l) (srcSB l)ᵀ ∧
    Bplus l U d = B24 l U d - resol (sym l U d) (srcSB l) (srcSB l)ᵀ := by
  simp only [Bminus,Bplus,B24,antiSrc,symSrc,resol_add,resol_sub,add_resol,sub_resol,
    resol_flip,resol_swap (sym l U d) (srcSB l)ᵀ (srcSB l)]
  constructor <;> ring

theorem anis_eq (l : Levels) (U d : ℝ) :
    anis l U d = J l U d - B22 l U d - B44 l U d + 2*Bminus l U d := by
  rw [anis,J,(split_resol l U d).1,(split_resol l U d).2]
  ring

variable {l : Levels} {U d : ℝ}

theorem Matches.bound22 (h : Matches l U d) : 0 ≤ B22 l U d ∧ B22 l U d < 2 := by
  refine ⟨resol_nonneg h.nonneg _,?_⟩
  have hn : br (srcSS l) (srcSS l) ≤ 3 := by
    rw [ss_norm]
    exact sub_le_self _ (by positivity)
  have hv : (3/2+gap)*B22 l U d ≤ br (srcSS l) (srcSS l) :=
    h.aboveSS.bound (by norm_num [gap])
  unfold gap at hv
  linarith

theorem Matches.bound44 (h : Matches l U d) : 3/4 ≤ B44 l U d ∧ B44 l U d < 26/5 := by
  have ha : Above (sym l U d) (srcBB l) (gap+19/25) := h.aboveBB
  have hp : 0 < gap+19/25 := by norm_num [gap]
  constructor
  · have ht := variational h.nonneg ha hp ((1/3:ℝ) • srcBB l)
    rw [br_smul,scalar_joint] at ht
    unfold B44
    linarith [h.bb_trial]
  · have hn : br (srcBB l) (srcBB l) ≤ 4 := by
      rw [bb_norm]
      exact sub_le_self _ (by positivity)
    have hv := ha.bound hp
    unfold gap at hv
    unfold B44
    linarith

theorem Matches.boundMinus (h : Matches l U d) :
    0 ≤ Bminus l U d ∧ Bminus l U d ≤ 67/210 := by
  refine ⟨div_nonneg (resol_nonneg h.nonneg _) (by norm_num),?_⟩
  have hv : peak * resol (sym l U d) (antiSrc l) (antiSrc l) ≤ br (antiSrc l) (antiSrc l) :=
    h.aboveMinus.bound (by norm_num [peak])
  unfold peak at hv
  unfold Bminus
  linarith [h.anti_bound]

theorem Matches.trialLower (h : Matches l U d) (t : Five) (hm : 0 < mass t)
    (hc : cost l U d t ≤ 41/1000 * mass t)
    (ha : 27/20 * Real.sqrt (mass t) ≤ aS l (coords t))
    (hb : 47/50 * Real.sqrt (mass t) ≤ aB l (coords t)) :
    39 ≤ Bplus l U d := by
  have hp : Above (sym l U d) (srcSB l) (gap+gap) := h.aboveSB
  have hs : Above (sym l U d) (symSrc l) (gap+gap) := above_sub hp hp.transpose
  have he := variational h.nonneg hs (by norm_num [gap]) ((15/mass t) • pairTrial t)
  rw [br_smul,scalar_joint,trial_overlap,trial_cost] at he
  have hu := mul_le_mul ha hb (by positivity) ((by positivity : 0 ≤ (27:ℝ)/20 *
    Real.sqrt (mass t)).trans ha)
  have hu' : 1269/1000 * mass t ≤ aS l (coords t) * aB l (coords t) := by
    linarith [Real.sq_sqrt hm.le]
  unfold Bplus
  apply le_div_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine le_trans ?_ he
  field_simp
  linarith

theorem Matches.boundPlus (h : Matches l U d) : 39 ≤ Bplus l U d := by
  rcases split_box h.parameters with h0|h1
  · exact h.trialLower trial0 (by rw [mass0]; norm_num) (h.cost0_bound h0) h.aS0 h.aB0
  · exact h.trialLower trial1 (by rw [mass1]; norm_num) (h.cost1_bound h1) h.aS1 h.aB1

theorem Matches.exchange (h : Matches l U d) :
    38 < J l U d ∧ 31 < anis l U d ∧ 11/100 < J l U d - anis l U d := by
  obtain ⟨hu,hv⟩ := h.bound22
  obtain ⟨hw,hx⟩ := h.bound44
  obtain ⟨hy,hz⟩ := h.boundMinus
  rw [anis_eq,J]
  refine ⟨?_,?_,?_⟩ <;> linarith [h.boundPlus]

end Local
end Plaquette
