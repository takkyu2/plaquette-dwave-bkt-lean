module

public import Plaquette.TwinMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A lower bound on the coefficient at zero winding in both directions. It follows from real twist positivity, with no sign condition on the other coefficients. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

theorem Laurent.floor {J : Type} [Fintype J] {F : (J → ℂ) → ℂ}
    {a : Freq J → ℂ} {l u : ℝ} (h : Laurent F a)
    (he : ∀ x : J → ℝ, ‖F (irot x) - u‖ ≤ u-l) : l ≤ (a 0).re := by
  classical
  let b : Freq J → ℂ := fun j => if j = 0 then u else 0
  have hh : Laurent (fun z => F z - u) (a-b) := by
    intro z
    have hx : HasSum (fun j => Complex.exp (phase j z) * b j) (u:ℂ) := by
      have h0 := hasSum_ite_eq (0:Freq J) (u:ℂ)
      refine h0.congr_fun fun j => ?_
      by_cases hj : j = 0
      · simp [hj,b,phase]
      simp [hj,b]
    simpa only [Pi.sub_apply,mul_sub] using (h z).sub hx
  have ht := hh.estimate 0 0 (M:=u-l) (fun x => by rw [zero_add]; exact he x)
  simp only [phase_zero,Complex.zero_re,Real.exp_zero,one_mul,Pi.sub_apply] at ht
  have hu := (Complex.abs_re_le_norm _).trans ht
  simp only [b,ite_true,Complex.sub_re,Complex.ofReal_re] at hu
  linarith [(abs_le.mp hu).1]

open scoped ComplexConjugate

theorem zero_imaginary {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}
    (h : A.IsSymm) {n : ℕ} (T : Bond n → Matrix J J ℝ) (t : AnglesR) :
    (allTrace A T (traceField (inR t))).im = 0 := by
  have he : (gen A T 1 (traceField (inR t))).IsHermitian := by
    simp only [IsHermitian,gen,Pi.one_apply,one_mul,conjTranspose_add,conjTranspose_sum,
      conjTranspose_smul,liftR_star,h.eq,transpose_transpose,Complex.star_def,
      ← Complex.exp_conj,map_neg,traceField,inR,imaginary_seam,neg_neg]
    exact congrArg _ (sum_congr rfl fun _ _ => add_comm _ _)
  rw [allTrace,linkTrace,liftR_one,mul_one,← Complex.conj_eq_iff_im,← Complex.star_def,
    ← trace_conjTranspose,he.exp.eq]

theorem angles_irot (x : AnglesR) : angles (irot x) = inR (fun i => 2*x i) := by
  funext i
  simp [angles,irot,inR,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ)

theorem line_reverse (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (i : Bool) (b t : ℝ) :
    baseZ c n k β (axisLine i b 0) ≤
      Real.exp (16*Real.pi*bare c β) * baseZ c n k β (axisLine i b t) := by
  let f := fun s => baseZ c n k β (axisLine i b s)
  have hp : Function.Periodic f (4*Real.pi) := line_period c n k β i b hk
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < 4 * Real.pi by positivity) t 0
  have hlt : |t - j • (4 * Real.pi)| ≤ 4*Real.pi := by
    rw [abs_of_nonneg hj.1]; simpa using hj.2.le
  have hb : 0 ≤ bare c β := by unfold bare; have := budget_nonneg c; positivity
  have h := variation (line_continuous c n k β i b hk) hb
    (fun x => by rw [line_period c n k β i b hk]) (line_curvature c n k β i b hk hβ) 0 hlt
  rw [zero_add] at h
  change |Real.log (f (t-j • (4*Real.pi))) - Real.log (f 0)| ≤ _ at h
  rw [hp.sub_zsmul_eq] at h
  have he := Real.exp_le_exp.mpr
    (show Real.log (f 0) ≤ 16*Real.pi*bare c β + Real.log (f t) by
      nlinarith [(abs_le.mp h).1,mul_le_mul_of_nonneg_right hlt hb])
  rw [Real.exp_log (show 0 < f 0 from baseZ_pos c n k β hk _),Real.exp_add,
    Real.exp_log (show 0 < f t from baseZ_pos c n k β hk _)] at he
  exact he


def least (p : ℝ) := Real.exp (-(32*Real.pi*p))

theorem real_floor (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (t : AnglesR) :
    2 * least (bare c β) * Z k (H c n) β ≤ baseZ c n k β t := by
  have hf := line_reverse c n k β hk hβ false (t true) (t false)
  have ht := line_reverse c n k β hk hβ true 0 (t true)
  rw [show axisLine false (t true) (t false) = t by funext i; cases i <;> rfl,
    show axisLine false (t true) 0 = axisLine true 0 (t true) by funext i; cases i <;> rfl] at hf
  rw [show axisLine true 0 0 = 0 by funext i; cases i <;> rfl,baseZ_zero c n k β hk] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,show 16*Real.pi*bare c β+16*Real.pi*bare c β =
    32*Real.pi*bare c β by ring] at hh
  rw [least,Real.exp_neg,mul_comm 2, mul_assoc,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hh

end Harmonic
end Plaquette
