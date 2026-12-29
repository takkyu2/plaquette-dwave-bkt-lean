module

public import Plaquette.Loam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform changes of origin have no cost and preserve the extracted neutral scalar. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


theorem translated (φ ψ : Face n) (P : Packet n) :
    shiftBy (φ+ψ) P = shiftBy φ (shiftBy ψ P) := by
  induction P using packet_induction with
  | atom z =>
    simp only [shift_atom,map_smul,smul_smul,character,pairWith,Pi.add_apply,
      Complex.ofReal_add,add_mul,sum_add_distrib,Complex.exp_add,mul_comm]
  | add _ _ hu hv => rw [map_add,map_add,map_add,hu,hv]
  | scale _ _ hu => rw [map_smul,map_smul,map_smul,hu]

def origin (n : ℕ) (t : ℝ) : Face n := fun _ => t

theorem real_zero {f : Face n} {p : ℝ}
    (u : AtScale X (margin j) (lengthR j) 1 f p) (t : ℝ) :
    f ⬝ᵥ origin n t = 0 := by
  simp only [origin,dotProduct,← Finset.sum_mul,u.zero_sum,zero_mul]

theorem stationary (g : Test.Bound s h j X P M) (t : ℝ) :
    Test.Bound s h j X (shiftBy (origin n t) P) M := by
  refine ⟨g.nonneg,?_⟩
  intro T N H
  rw [shift_act]
  apply g.cost
  refine ⟨(character_regular _).mul H.regular,H.nonneg,?_⟩
  intro z m I η p q a
  have he := H.le a
  rw [norm_mul,show ‖character (origin n t) z‖ = 1 by
    rw [a.write,character_size,real_zero a.realPart,Real.exp_zero],one_mul]
  exact he

theorem unchanged (g : Test.Bound s h j X P M) (t : ℝ) :
    fixed (shiftBy (origin n t) P) = fixed P := by
  rw [fixed,shift_act,fixed,← sub_eq_zero,← map_sub]
  suffices H : Guard s h j X ((fun z => character (origin n t) z * clear z) - clear) 0 by
    apply norm_eq_zero.mp
    exact le_antisymm ((g.cost H).trans_eq (zero_mul _)) (norm_nonneg _)
  refine ⟨((character_regular _).mul (clear_regular n)).sub (clear_regular n),le_rfl,?_⟩
  intro z m I η p q a
  rw [Pi.sub_apply,zero_mul]
  by_cases hm : m = 0
  · have hη : η ⬝ᵥ origin n t = 0 := by
      simp [origin,dotProduct,← Finset.sum_mul,a.total,hm]
    have hz : character (origin n t) z = 1 := by
      rw [a.write,character,tag,pair_value,real_zero a.realPart,hη]
      simp
    rw [hz,one_mul,sub_self,norm_zero]
  simp [a.write,clear,tag,hm]

end Loam
end Coarse
end Plaquette
