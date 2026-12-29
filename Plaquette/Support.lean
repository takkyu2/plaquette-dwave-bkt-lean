module

public import Plaquette.Spectral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sector-sensitive lower edges of the one-plaquette spectrum. A vector
in an odd sector is orthogonal to *every* eigenvector below the
corresponding threshold, even in a degenerate eigenspace. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Sparse Tensor

def base (l : Levels) (U d : ℝ) := shifted U d l.X l.Y 0
theorem sym (l : Levels) (U d : ℝ) : (base l U d).IsSymm :=
  (localH_symm _ _ _).sub ((isSymm_one).smul _)

variable {l : Levels} {U d e c : ℝ} {x y : Vec}

theorem Matches.nonneg (h : Matches l U d) (i : Fock Orb) : 0 ≤ level (sym l U d) i := by
  have he := h.fock_gap (mode (sym l U d) i)
  rw [projection_error,← base,mode_eigen (sym l U d),dotProduct_smul,smul_eq_mul,
    mode_norm,mul_one] at he
  exact le_trans (mul_nonneg (by norm_num [gap]) (sum_nonneg fun _ _ => mul_self_nonneg _)) he

theorem shift_eq (l : Levels) (U d c : ℝ) (x : Vec) :
    shifted U d l.X l.Y c *ᵥ x = base l U d *ᵥ x - c • x := by
  simp only [base,shifted,add_smul,add_zero,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec]
  abel

theorem Frame.tr_smul (f : Frame) (x : Vec) (a : ℝ) (i : Fin f.b.size) :
    f.transform (readV (a • x)) i = a * f.transform (readV x) i := run_smul _ _ _

theorem Frame.vanish (f : Frame) (hi : f.interAll = true) (hw : ∀ i, 0 ≤ f.b.weight i)
    (hg : f.b.good U d l.X l.Y c) (he : base l U d *ᵥ x = e • x) (hc : e < c)
    (i : Fin f.b.size) : (f.b.weight i:ℝ) * f.transform (readV x) i = 0 := by
  have ha : 0 ≤ f.energy U d l.X l.Y c x := hg _
  rw [f.energy_eq U d l.X l.Y c x hi,shift_eq,he,← sub_smul,form] at ha
  simp only [tr_smul] at ha
  have hn : ∀ j, 0 ≤ (f.b.weight j:ℝ) * f.transform (readV x) j * f.transform (readV x) j := by
    intro j
    rw [mul_assoc]
    exact mul_nonneg (by exact_mod_cast hw j) (mul_self_nonneg _)
  have hz : ∑ j, (f.b.weight j:ℝ) * f.transform (readV x) j * f.transform (readV x) j = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (sum_nonneg fun j _ => hn j)
    have hh := mul_neg_of_neg_of_pos (sub_neg.mpr hc) h
    rw [Finset.mul_sum] at hh
    exact (not_lt.mpr ha) (by simpa only [mul_left_comm,mul_assoc,mul_comm] using hh)
  have hh := (sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp hz i (mem_univ _)
  rcases mul_eq_zero.mp hh with hh|hh
  · exact hh
  · rw [hh,mul_zero]

theorem Frame.form_other (f : Frame) (hi : f.interAll = true) {n : ℤ}
    (hy : electrons.mat *ᵥ y = (n:ℝ) • y) (hne : f.b.ne ≠ n) (x : Vec) :
    f.form (readV x) (readV y) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have e := (f.actions hi i y).2.2.2
  rw [hy,tr_smul] at e
  have hn : (n:ℝ) ≠ f.b.ne := by exact_mod_cast Ne.symm hne
  have hh : f.transform (readV y) i = 0 := by
    by_contra h
    exact hn (mul_right_cancel₀ h e)
  rw [hh,mul_zero]

theorem all_dot (x y : Vec) :
    sumForm (flatten packets) (readV x) (readV y) = 144 * (x ⬝ᵥ y) := by
  rw [sumForm_eq,dotProduct,← Equiv.sum_comp equiv (fun s => x s * y s),Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hv := of_decide_eq_true ((allFin_eq _).mp states_once s)
  rw [packet_sum _ states_cover,hv,Nat.cast_one,mul_one,mul_left_comm]
  rfl

theorem high_of_odd {n : ℤ} (hn : n ≠ 2 ∧ n ≠ 4) {f : Frame}
    (hf : f ∈ flatten packets) (he : f.b.ne = n) : f ∈ highFrames := by
  rw [split_frames] at hf
  simp only [highFrames,List.mem_append,List.mem_cons] at hf ⊢
  rcases hf with ha|rfl|hb|rfl|hc
  · exact .inl (.inl ha)
  · exact (hn.1 he.symm).elim
  · exact .inl (.inr hb)
  · exact (hn.2 he.symm).elim
  · exact .inr hc

theorem Matches.orth_sector (h : Matches l U d) (he : base l U d *ᵥ x = e • x)
    {n : ℤ} (hn : n ≠ 2 ∧ n ≠ 4) (hy : electrons.mat *ᵥ y = (n:ℝ) • y)
    (hc : e < floorGap n / 1000) : x ⬝ᵥ y = 0 := by
  suffices sumForm (flatten packets) (readV x) (readV y) = 0 by
    rw [all_dot] at this
    linarith
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  have hi := List.all_eq_true.mp full_inter _ hf
  by_cases hne : f.b.ne = n
  · have hh := high_of_odd hn hf hne
    have hp := List.all_eq_true.mp excited_checks f hh
    have hw : ∀ i, 0 ≤ f.b.weight i := by
      simp only [Band.passes,Bool.and_eq_true,allFin_eq,decide_eq_true_eq] at hp
      exact hp.1
    rw [← hne] at hc
    exact sum_eq_zero fun i _ => by
      rw [f.vanish hi hw (excited_bounds h f hh) he hc,zero_mul]
  · exact f.form_other hi hy hne _

end Local
end Plaquette
