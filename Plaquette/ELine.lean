module

public import Plaquette.EChecks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! In the five-dimensional multiplicity space at most one direction can
lie below 21/10. This does not require identifying or selecting an
eigenvector continuously, nor a simplicity hypothesis for the full matrix. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

abbrev Five := Fin 5 → ℝ

def W : Sq (Fin 5) := diagonal fun i => (band57.weight i:ℝ)

def blockE (l : Levels) (U d : ℝ) : Sq (Fin 5) :=
  Matrix.of (band57.coe U d l.X l.Y peak)

def profile (x : Vec) (s a : Bool) : Five := (ef s a).transform (readV x)

theorem blockE_sym (l : Levels) (U d : ℝ) : (blockE l U d).IsSymm := by
  have ht : ∀ i j, band57.t i j = band57.t j i := by decide +kernel
  have hd : ∀ i j, band57.d i j = band57.d j i := by decide +kernel
  ext i j
  change band57.coe U d l.X l.Y peak j i = band57.coe U d l.X l.Y peak i j
  erw [Band.coe,Band.coe,ht j i,hd j i]
  by_cases h : i = j
  · subst j; rfl
  · erw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem W_pos {z : Five} (hz : z ≠ 0) : 0 < z ⬝ᵥ (W *ᵥ z) := by
  have hw : ∀ i, 0 < band57.weight i := by decide +kernel
  rw [dotProduct]
  simp only [W,mulVec_diagonal]
  have h (i : Fin 5) : 0 < (band57.weight i:ℝ) := by exact_mod_cast hw i
  refine sum_pos' (fun i _ => ?_) ?_
  · rw [mul_left_comm]
    exact mul_nonneg (h _).le (mul_self_nonneg _)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    refine ⟨i,mem_univ _,?_⟩
    rw [mul_left_comm]
    exact mul_pos (h i) (mul_self_pos.mpr hi)

variable {l : Levels} {U d e f : ℝ} {x y : Vec}

theorem profile_eq (he : base l U d *ᵥ x = e • x) (s a : Bool) :
    blockE l U d *ᵥ profile x s a = (e-peak) • (W *ᵥ profile x s a) := by
  funext i
  have ht := (ef s a).row_eq U d l.X l.Y peak x (e_inter _ _) i
  erw [shift_eq,he,← sub_smul,Frame.tr_smul] at ht
  rw [Pi.smul_apply,W,mulVec_diagonal,smul_eq_mul,mul_left_comm]
  exact ht.symm

theorem Matches.rest_pos (h : Matches l U d) (z : Five) (hz : z 0 = 0) :
    0 ≤ z ⬝ᵥ (blockE l U d *ᵥ z) := by
  have ht := Band.fast_good skip0_fast h (fun i => z i.succ)
  change 0 ≤ quad (band57.coe U d l.X l.Y peak) z
  erw [quad,Fin.sum_univ_succ,hz,zero_mul,zero_add]
  refine ht.trans_eq (sum_congr rfl fun i _ => ?_)
  erw [Fin.sum_univ_succ (f := fun j : Fin 5 => band57.coe U d l.X l.Y peak i.succ j * z j),
    hz,mul_zero,zero_add]
  refine congrArg (z i.succ * ·) (sum_congr rfl fun j _ => ?_)
  by_cases eq : j = i
  · subst j
    erw [Band.coe,Band.coe,ite_eq_left rfl,ite_eq_left rfl]
    rfl
  have ne : j.succ ≠ i.succ := fun e => eq (Fin.succ_inj.mp e)
  erw [Band.coe,Band.coe,ite_eq_right eq,ite_eq_right ne]
  rfl

theorem e_switch {A : Sq (Fin 5)} (h : A.IsSymm) (z w : Five) :
    z ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ z) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h.eq,dotProduct_comm]

theorem Matches.no_rest (h : Matches l U d) {z : Five}
    (he : blockE l U d *ᵥ z = (e-peak) • (W *ᵥ z)) (hp : e < peak) (hz : z 0 = 0) :
    z = 0 := by
  by_contra hn
  have ht := h.rest_pos z hz
  rw [he,dotProduct_smul,smul_eq_mul] at ht
  exact ht.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hp) (W_pos hn))

theorem Matches.one_line (h : Matches l U d) {z w : Five}
    (he : blockE l U d *ᵥ z = (e-peak) • (W *ᵥ z)) (hp : e < peak)
    (hf : blockE l U d *ᵥ w = (f-peak) • (W *ᵥ w)) (hq : f < peak) :
    z = 0 ∨ ∃ t : ℝ, w = t • z := by
  by_cases hz : z 0 = 0
  · exact Or.inl (h.no_rest he hp hz)
  right
  let t := w 0 / z 0
  have ht : (w - t • z) 0 = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hz,sub_self]
  refine ⟨t,sub_eq_zero.mp ?_⟩
  by_cases hh : f = e
  · subst f
    apply h.no_rest _ hp ht
    rw [mulVec_sub,mulVec_smul,hf,he,mulVec_sub,mulVec_smul,smul_sub,smul_comm t]
  have hc := e_switch (blockE_sym l U d) z w
  rw [hf,he,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    e_switch (A := W) (diagonal_transpose _) w z] at hc
  have hz' : z ⬝ᵥ (W *ᵥ w) = 0 := by
    by_contra hn
    exact hh (sub_left_inj.mp (mul_right_cancel₀ hn hc))
  by_cases hw : w = 0
  · simp [hw,t]
  have ht' := h.rest_pos _ ht
  simp only [mulVec_sub,mulVec_smul,he,hf,sub_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,e_switch (A := W) (diagonal_transpose _) w z,
    hz',mul_zero] at ht'
  have e₁ := mul_neg_of_neg_of_pos (sub_neg.mpr hq) (W_pos hw)
  have e₂ := mul_neg_of_neg_of_pos (sub_neg.mpr hp) (W_pos (show z ≠ 0 from fun h => hz (h ▸ rfl)))
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) e₂.le]

theorem Matches.profiles (h : Matches l U d)
    (he : base l U d *ᵥ x = e • x) (hp : e < peak)
    (hf : base l U d *ᵥ y = f • y) (hq : f < peak) (s a t b : Bool) :
    profile x s a = 0 ∨ ∃ r : ℝ, profile y t b = r • profile x s a :=
  h.one_line (profile_eq he s a) hp (profile_eq hf t b) hq

end Local
end Plaquette
