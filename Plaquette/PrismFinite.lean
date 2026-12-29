module

public import Plaquette.PrismCentral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! An exact finite positive sum of separated weights for the two-particle Green form. Each shift kills one more positive eigenmode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

abbrev Forms := List (ℝ × Op Orb)
def Positive (K : Op Orb) (l : Forms) : Prop :=
  ∀ e ∈ l, 0 < e.1 ∧ FunctionOf K e.2

def applyAll (l : Forms) (f : Op Orb → ℝ) := (l.map fun e => e.1 * f e.2).sum

theorem apply_nil (f : Op Orb → ℝ) : applyAll [] f = 0 := rfl
theorem apply_cons (a : ℝ) (W : Op Orb) (t : Forms) (f : Op Orb → ℝ) :
    applyAll ((a,W)::t) f = a*f W + applyAll t f := by
  simp [applyAll]

namespace Clean
variable {K : Op Orb} (p : Clean K)
include p

theorem kill (i : Fock Orb) (z : 0 < level p.symm i) :
    transform p z *ᵥ mode p.symm i = 0 := by
  rw [T_mode,← two_mul,mul_inv_cancel₀ (by positivity),sub_self,zero_smul]

theorem separated_aux (S : Finset (Fock Orb)) (V : Op Orb)
    (v : FunctionOf K V)
    (g : ∀ i ∉ S, 0 < level p.symm i → Vᵀ *ᵥ mode p.symm i = 0) :
    ∃ l : Forms, Positive K l ∧ ∀ (X Y : Op Orb), Above p.symm X 0.0232 →
      resol p.symm X (act V V Y) = applyAll l (fun A => br X (act A A Y)) := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
    refine ⟨[],by simp [Positive],fun X Y _ => ?_⟩
    rw [apply_nil,resol_eq]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [fourier_apply p.symm (act V V Y),br_comm,act_adj,act_rank]
    rcases (p.levels i).eq_or_lt with a|a
    · rcases (p.levels j).eq_or_lt with b|b
      · rw [omega,←a,←b,add_zero,div_zero]
      · rw [g j (by simp) b]
        simp [br_entries]
    · rw [g i (by simp) a]
      simp [br_entries]
  | @insert i S _ ih =>
    rcases (p.levels i).eq_or_lt with z|z
    · apply ih V v
      intro j e h
      exact g j (by simp [e];rintro rfl;linarith only [z,h]) h
    · have q : ∀ j ∉ S, 0 < level p.symm j →
          (transform p z * V)ᵀ *ᵥ mode p.symm j = 0 := by
        intro j e h
        by_cases w : j = i
        · subst j
          rw [transpose_mul,←mulVec_mulVec,(T_symm p z).eq,kill p i z,mulVec_zero]
        · rw [((FunctionOf.T_of p z).mul v).symm.eq,←mulVec_mulVec,←v.symm.eq,
            g j (by simp [e,w]) h,mulVec_zero]
      obtain ⟨l,r,s⟩ := ih _ ((FunctionOf.T_of p z).mul v) q
      refine ⟨(2*level p.symm i,R p z * V)::l,?_,fun X Y x => ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact ⟨mul_pos (by norm_num) z,(FunctionOf.R_of p z).mul v⟩
        · exact r a h
      · rw [apply_cons,p.one_step z x (by norm_num),act_comp,act_comp,s X Y x]

theorem separated :
    ∃ l : Forms, Positive K l ∧ ∀ (X Y : Op Orb), Above p.symm X 0.0232 →
      resol p.symm X Y = applyAll l (fun A => br X (act A A Y)) := by
  obtain ⟨l,s,h⟩ := p.separated_aux univ 1 (FunctionOf.one _) (by simp)
  refine ⟨l,s,fun X Y x => ?_⟩
  rw [←h X Y x,show act 1 1 Y = Y by rw [act,one_mul,transpose_one,mul_one]]

end Clean

end Prism

end Seven
end Plaquette
