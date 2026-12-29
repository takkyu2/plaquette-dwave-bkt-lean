module

public import Plaquette.SlabMean
public import Plaquette.PlatePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Line averages on the two-dimensional torus. The contact term needs no extra spatial normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


open Flow (length length_pos length_card)
variable (a : Fin 2)

theorem strip_work (u v : Cycle d) (f : Profile 2 d)
    (he : lap f = plane a u - plane a v) :
    length d * dir f f = ∑ t, diff a u v f t := by
  have hp := length_pos d
  rw [← lap_apply,he]
  simp only [plane,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
    mul_assoc,← Finset.mul_sum,sum_sheet,diff,show (2:ℕ)-1 = 1 from rfl,pow_one]
  field_simp

theorem strip_power (u v : Cycle d) (f : Profile 2 d)
    (he : lap f = plane a u - plane a v) :
    dir f f ≤ 1/4 := by
  have hp := length_pos d
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (diff a u v f)
  simp only [one_mul,one_pow,sum_const,card_univ,count_slices,nsmul_eq_mul,mul_one,
    ← strip_work a u v f he,show (2:ℕ)-1 = 1 from rfl,pow_one] at ht
  rcases (dir_nonneg f).eq_or_lt with hh|hh
  · rw [← hh]; positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < length d^2 * dir f f by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left (line_loss a u v f) hp.le]

theorem strip_upper {Q : Profile 2 d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Dominated Q c)
    (u v : Cycle d) : Q (plane a u - plane a v) ≤ c/4 := by
  obtain ⟨f,he,_⟩ := poisson (w := plane a u - plane a v)
    (by simp only [Pi.sub_apply,sum_sub_distrib,sum_plane,sub_self])
  rw [← he]
  exact (h f).trans ((mul_le_mul_of_nonneg_left (strip_power a u v f he) hc).trans_eq
    (by ring))

theorem strip_average (d : ℕ) :
    (length d)⁻¹ • (∑ u : Cycle d, plane a u) = Sheet.uniform d := by
  funext x
  simp only [plane,sheetAt,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    ← Finset.mul_sum,sum_ite_eq,mem_univ,ite_true,Sheet.uniform,volume_count]
  simp only [← mul_inv, mul_one]; norm_num; ring

theorem strip_relative {Q : Profile 2 d → ℝ} (h : Reflections Q)
    {r : ℝ} (h₀ : ∀ i j, -r ≤ Q (plane a i - plane a j)) (z : Cycle d) :
    Q (Sheet.uniform d) ≤ Q (plane a z) + r/2 := by
  rw [← strip_average a,h.smul,h.all]
  have hb (u v : Cycle d) : cov Q (plane a u) (plane a v) ≤ Q (plane a z) + r/2 := by
    rw [plane_cov a h u v z]
    linarith only [h₀ u v]
  have ht := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => hb u v
  refine le_trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,length_card]
  have hL := length_pos d
  exact le_of_eq (by field_simp)

theorem strip_lower (hd : 0 < d) (hn : 64 + 2*2 ≤ 70)
    {g β : ℝ} {N : ℕ} (hg : 0 ≤ g) (hβ : 80*N ≤ β) (hN : 0 < N) (i j : Cycle d) :
    -(440000/(N:ℝ)) ≤ responseQ hd hn g β N (plane a i - plane a j) := by
  rw [combined_form]
  apply Net.clock_price _ hg hβ hN
  rw [mass_square (by decide)]
  refine (sum_le_sum (fun z _ => abs_sub (plane a i z) (plane a j z))).trans ?_
  rw [sum_add_distrib]
  change Time.mass (plane a i) + Time.mass (plane a j) ≤ _
  norm_num [plane_mass]
end Layer


end Crystal
end Plaquette
