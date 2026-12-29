module

public import Plaquette.ITail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform quantitative Gaussian replacement on a whole coupling interval. Rates are expressed in electron units at the end. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

variable {ε : ℝ}

theorem close_mode (h : 0 < ε) (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 1 ≤ K →
      |chain n K k - step K k| ≤ ε * Real.exp (-4*|(k:ℝ)|) := by
  obtain ⟨C,_,hc⟩ := mode k
  have hh : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul C
  filter_upwards [eventually_ge_atTop 1,hh.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε * Real.exp (-4*|(k:ℝ)|)))] with n hn hu
  exact fun K hK => (hc n hn K hK).trans hu.le

theorem uniform (h : 0 < ε) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → K ≤ b → ∀ k : ℤ,
      |chain n K k - step K k| ≤ ε * Real.exp (-4*|(k:ℝ)|) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (25*b - Real.log ε)
  have hh : ∀ᶠ n : ℕ in atTop, ∀ j : ↥(Theta.band m), ∀ K : ℝ, 1 ≤ K →
      |chain n K j.val - step K j.val| ≤ ε * Real.exp (-4*|(j.val:ℝ)|) :=
    eventually_all.mpr (fun j => close_mode h j.val)
  filter_upwards [eventually_ge_atTop 5,hh] with n hn hs
  intro K hK hK' k
  by_cases he : k ∈ Theta.band m
  · exact hs ⟨k,he⟩ _ hK
  have ht : (m:ℝ) < |(k:ℝ)| := by
    exact_mod_cast lt_of_not_ge (mt Theta.mem_band.mpr he)
  refine (step_err hn (zero_lt_one.trans_le hK) hK' k).trans ?_
  rw [← Real.exp_log h,← Real.exp_add,Real.exp_le_exp]
  linarith

def segment (x : ℝ) (j : ℤ) := if Even j then ratio x (j/2) else 0

theorem segment_eq (x : ℝ) (j : ℤ) : segment x (2*j) = ratio x j := by
  rw [segment,ite_eq_left (even_two_mul _),show (2*j)/2 = j by omega]

theorem segment_bound (h : 0 ≤ x) (j : ℤ) : |segment x j| ≤ 1 := by
  unfold segment
  split
  · rw [abs_of_nonneg (ratio_nonneg h _)];exact ratio_le h _
  norm_num

theorem base_eq (ha : 1 ≤ a) (k : ℤ) :
    Veil.pairBase a (2*k) = step (2*a^2) k := by
  have he := Veil.base_even a k
  rw [two_mul k,he,Seed.Coat.base,Theta.bell,Theta.target,step]
  have : 0 < a := zero_lt_one.trans_le ha
  congr 1
  field_simp
  ring

theorem even_uniform (h : 0 < ε) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 1 ≤ a → 2*a^2 ≤ b → ∀ j : ℤ,
      |segment (n*(2*a^2)) j ^ n - Veil.pairBase a j| ≤ ε * Real.exp (-2*|(j:ℝ)|) := by
  filter_upwards [eventually_ge_atTop 1,uniform h b] with n hn hs
  intro a ha hb j
  by_cases he : Even j
  · obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp he
    rw [segment_eq,base_eq ha,Int.cast_mul,Int.cast_ofNat,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),show -2*(2*|(k:ℝ)|) = -4*|(k:ℝ)| by ring]
    exact hs _ (by nlinarith) hb k
  rw [segment,ite_eq_right he,Veil.pairBase,ite_eq_right he,zero_pow (by omega),sub_zero,abs_zero]
  positivity

end Circle
end Plaquette
