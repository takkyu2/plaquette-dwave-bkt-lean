module

public import Plaquette.TiltedNext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform pulse estimates including the initial microscopic scales. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

def rough := 12*Real.exp 8194

theorem rough_pos : 0 < rough := by unfold rough; positivity

theorem unit_mon (s : ℝ) (hu : h ≤ 1) (hr : spanR j ≤ side n)
    (ha : UnitMode o U) :
    Test.Bound s h j {o} (mon (0,U)) (Real.exp 8194) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨I,hI,hv,hi⟩ := (hx j).test hr
  have hm : 1+1+1+12*spanR j+1 ≤ margin j := by
    unfold margin; have := span_pos j; omega
  have hd : Paid s j {o} (0,pack x 0) 0 I 0 (2/lengthR j) 0 :=
    ⟨by rw [hI]; rfl,by simp,fun i => (hv i).mono hm (Subset.refl _),
     by rw [hI]; exact (hx j).mono (Subset.refl _) (by omega) le_rfl,.null⟩
  apply (Test.Bound.atom h hd).mono
  unfold chargeFee
  refine (mul_le_mul_of_nonneg_right hi.pay (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,add_zero]
  have hp : 2/lengthR j ≤ 2 := div_le_self (by norm_num) (one_length _)
  have hh : 0 ≤ 2/lengthR j := div_nonneg (by norm_num) (lengthR_pos _).le
  linarith [pow_le_pow_left₀ hh hp 2,mul_le_of_le_one_left hh hu]

theorem unit_cost (s : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) (hr : spanR j ≤ side n)
    (ha : UnitMode o U) :
    Test.Bound s h j {o} (pulse U) (rough*dial j^2) := by
  by_cases hd : dial j ≤ 1
  · apply (ha.cost hh hu hr hd (mem_singleton_self _) s).mono
    unfold rough
    gcongr; norm_num
  have hb : UnitMode o (-U) := by
    obtain ⟨x,rfl,hx⟩ := ha
    refine ⟨-x,by rw [← pack_neg,neg_zero],fun k => ?_⟩
    simpa using (hx k).mul (-1)
  apply ((((unit_mon s hu hr ha).add (unit_mon s hu hr hb)).scale (1/2:ℂ)).sub
    (Test.Bound.unit s h j {o})).mono
  unfold rough
  rw [norm_div,norm_one]; norm_num
  have he := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 8194)
  linarith [le_mul_of_one_le_right (Real.exp_pos 8194).le
    (one_le_pow₀ (not_le.mp hd).le (n:=2))]

end Coarse
end Plaquette
