module

public import Plaquette.Diffusion
public import Plaquette.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! A uniform two-terminal resistance bound on the periodic cubic grid. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


def neutral (x : Cube d) : Profile d := fun y => atomAt x y - 1/total d

theorem neutral_zero (x : Cube d) : ∑ y, neutral x y = 0 := by
  have hp := total_pos d
  simp only [neutral,atomAt,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,nsmul_eq_mul,card_univ]
  change 1 - total d * (1/total d) = 0
  field_simp
  ring

theorem centered_source (hd : 128 ≤ d) (x : Cube d) :
    ∃ f : Profile d, lap f = neutral x ∧ f x ≤ 0.2825 ∧ ∀ y, -0.017 ≤ f y := by
  obtain ⟨f,hf,hz⟩ := poisson (neutral_zero x)
  have he : dir f f = f x := by
    rw [← lap_apply,hf]
    simp only [neutral,atomAt,sub_mul,sum_sub_distrib,← Finset.mul_sum,hz,
      mul_zero,sub_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have hp := price_potential x (by omega) f (-1)
  rw [expectation,hz,zero_div] at hp
  refine ⟨f,hf,by linarith,heat_floor hd hz (by linarith) ?_⟩
  intro i
  rw [hf,neutral,neg_div]
  unfold atomAt
  split <;> linarith

theorem resistance (hd : 128 ≤ d) (x y : Cube d) :
    ∃ f : Profile d, lap f = atomAt x - atomAt y ∧ dir f f ≤ 0.599 := by
  obtain ⟨f,hf,hp,hl⟩ := centered_source hd x
  obtain ⟨v,hv,hq,hm⟩ := centered_source hd y
  have he : lap (f-v) = atomAt x - atomAt y := by
    have hh := lap_step f v 1
    rw [one_smul,one_smul,hf,hv] at hh
    rw [hh]
    funext z
    simp only [Pi.sub_apply,neutral]
    ring
  refine ⟨f-v,he,?_⟩
  rw [← lap_apply,he]
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,atomAt,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true]
  linarith only [hp,hq,hl y,hm x]

end Flow

end Crystal
end Plaquette
