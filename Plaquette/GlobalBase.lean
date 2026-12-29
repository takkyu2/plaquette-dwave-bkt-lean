module

public import Plaquette.PlaneCov
public import Plaquette.CubicOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A zero-mode floor with the single-source Green cost. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


open Flow (length length_pos)

theorem mean_eq (d : ℕ) :
    meanWeight d = (volume 3 d)⁻¹ • ∑ x : Grid 3 d, atomAt x := by
  ext t
  simp [meanWeight,atomAt]
  exact (Flow.count_cube d).symm

theorem mean_mass (d : ℕ) : Time.mass (meanWeight d) = 1 := by
  rw [Time.mass]
  simp only [meanWeight,abs_inv,abs_of_pos (pow_pos (length_pos d) 3),sum_const,nsmul_eq_mul,card_univ]
  exact (congrArg (· * (length d ^ 3)⁻¹) (Flow.count_cube d)).trans
    (mul_inv_cancel₀ (pow_pos (length_pos d) 3).ne')

theorem mean_zero (hd : 2 ≤ d) (x : Grid 3 d) :
    ∃ f, lap f = atomAt x - meanWeight d ∧ dir f f ≤ 0.2825 := by
  obtain ⟨f,hf,hz⟩ := poisson (Flow.neutral_zero x)
  have he : dir f f = f x := by
    rw [← lap_apply,hf]
    simp only [Flow.neutral,atomAt,sub_mul,sum_sub_distrib,← Finset.mul_sum,hz,
      mul_zero,sub_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have hp := Flow.price_potential x hd f (-1)
  rw [Flow.expectation,hz,zero_div] at hp
  refine ⟨f,hf.trans ?_,by linarith only [he,hp]⟩
  have hv : Flow.total d = length d^3 := Flow.count_cube d
  funext y
  simp only [Flow.neutral,hv,one_div,Pi.sub_apply,meanWeight]

theorem mean_cov {Q : Profile 3 d → ℝ} (h : Regular Q) :
    (∑ x : Grid 3 d, cov Q (atomAt x) (meanWeight d)) = volume 3 d * Q (meanWeight d) := by
  rw [← h.sum,← h.self,mean_eq d,h.scale _ _ ( _ • _ )]
  have hv := volume_pos 3 d
  field_simp

theorem mean_compare {Q : Profile 3 d → ℝ} (h : Regular Q)
    {r : ℝ} (hp : ∀ x, r ≤ Q (atomAt x) - Q (atomAt x - meanWeight d)) :
    r ≤ Q (meanWeight d) := by
  have hp' := sum_le_sum (s := univ) fun x _ => hp x
  simp only [h.minus,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,mean_cov h] at hp'
  apply le_of_mul_le_mul_left _ (volume_pos 3 d)
  unfold volume at *
  linarith only [hp']

variable {g β : ℝ} (hd : 0 < d) (hn : 64 + 2*3 ≤ 70)

theorem mean_floor (hl : 2 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    0.03834 ≤ responseQ hd hn g β (shots g) (meanWeight d) := by
  refine mean_compare (regular _ _ _ _ _) fun x => ?_
  have hq := retained_uniform hd hn he hg hi hb hc (moment_floor hd hn hg hi hb hc) x
  obtain ⟨f,hf,hp⟩ := mean_zero hl x
  rw [← hf]
  have hir := (infrared hd hn he hg (shots_fit hg hi hc) (by norm_num)
    (shots_pos hg hi) f).trans
    (mul_le_mul (small_chi hg hi) hp (dir_nonneg _) (by norm_num))
  linarith only [hir,hq,(abs_le.mp (retained_price hd hn hg hi hc x)).1]

theorem global_static (hl : 2 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    let X := probes hd hn g (meanWeight d)
    0.03833 ≤ distribution 3 d 64 g β (X * X) := by
  have heq := (abs_le.mp (response_price hd hn hg.le hi (shots_many hg hi)
    (shots_short hg hi hc) (by rw [mean_mass]; norm_num : Time.mass (meanWeight d) ≤ 2))).2
  refine le_trans ?_ (mean_max (generator_sym hd hn g) (shots_pos hg hi) (shots_fit hg hi hc)
    (probes_tr hd hn g (meanWeight d)))
  linarith only [heq,mean_floor hd hn hl he hg hi hb hc]

end Layer


end Crystal
end Plaquette
