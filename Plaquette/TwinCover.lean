module

public import Plaquette.TwinBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A volume-independent upper bound in a fixed bidisk of imaginary angles, with the real angles arbitrary. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ)

theorem line_comparison (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (i : Bool) (b t : ℝ) :
    baseZ c n k β (axisLine i b t) ≤
      Real.exp (16*Real.pi*bare c β) * baseZ c n k β (axisLine i b 0) := by
  let f := fun s => baseZ c n k β (axisLine i b s)
  have hp : Function.Periodic f (4*Real.pi) := line_period c n k β i b hk
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < 4 * Real.pi by positivity) t 0
  have hlt : |t - j • (4 * Real.pi)| ≤ 4*Real.pi := by
    rw [abs_of_nonneg hj.1]; simpa using hj.2.le
  have hb : 0 ≤ bare c β := by unfold bare; have := budget_nonneg c; positivity
  have h := short_step (line_continuous c n k β i b hk) hb
    (fun x => by rw [line_period c n k β i b hk]) (line_curvature c n k β i b hk hβ) 0 hlt
  rw [zero_add] at h
  change Real.log (f (t-j • (4*Real.pi))) - Real.log (f 0) ≤ _ at h
  rw [hp.sub_zsmul_eq] at h
  have he := Real.exp_le_exp.mpr
    (show Real.log (f t) ≤ 16*Real.pi*bare c β + Real.log (f 0) by
      nlinarith [mul_le_mul_of_nonneg_right hlt hb])
  rw [Real.exp_log (show 0 < f t from baseZ_pos c n k β hk _),Real.exp_add,
    Real.exp_log (show 0 < f 0 from baseZ_pos c n k β hk _)] at he
  exact he

theorem real_cover (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (t : AnglesR) :
    baseZ c n k β t ≤ 2 * Real.exp (32*Real.pi*bare c β) * Z k (H c n) β := by
  have hf := line_comparison c n k β hk hβ false (t true) (t false)
  have ht := line_comparison c n k β hk hβ true 0 (t true)
  rw [show axisLine false (t true) (t false) = t by funext i; cases i <;> rfl,
    show axisLine false (t true) 0 = axisLine true 0 (t true) by funext i; cases i <;> rfl] at hf
  rw [show axisLine true 0 0 = 0 by funext i; cases i <;> rfl,baseZ_zero c n k β hk] at ht
  refine (hf.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,show 16*Real.pi*bare c β+16*Real.pi*bare c β =
    32*Real.pi*bare c β by ring]
  ring

def locker (t s : AnglesR) :=
  dbl (liftR (localGen c k β n)) +
    ∑ e : Bond n, Real.cosh (s e.2 * weight e.2 e) • bulb c n k β t e

theorem sym_locker (t s : AnglesR) : (locker c n k β t s).IsSymm :=
  (dbl_symm (localGen_symm c k β n)).add
    (symm_sum _ _ fun _ => (rotor_symmetric _ _ _).smul _)

theorem locker_eq (z : Angles) :
    symmPart (dbl (gen (localGen c k β n) (edgeGen c k β) 1 (sweep z))) =
      locker c n k β (fun i => (z i).re) (fun i => (z i).im) := by
  simp only [gen,dbl_add,dbl_sum,Pi.one_apply,one_mul,symmPart_add_symm
    (dbl_symm (localGen_symm c k β n)),even_sum]
  exact congrArg _ (sum_congr rfl fun e _ =>
    cosh_bias (edgeGen c k β e) (weight e.2 e) (z e.2))

theorem locker_cover (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (t s : AnglesR)
    (hs : ∀ i, |s i| ≤ 4) :
    (exp (locker c n k β t s)).trace ≤ Real.exp (8*bare c β) * baseZ c n k β t := by
  let := sector_nonempty hk
  have hp : 0 ≤ bare c β := by have := budget_nonneg c; unfold bare; positivity
  refine Gibbs.endpoint (sym_locker c n k β t s) (sym_cabin c n k β t)
    (Gibbs.avg_le (sym_locker c n k β t s) ?_)
  rw [locker,cabin,add_sub_add_left_eq_sub,← sum_sub_distrib]
  have hh (e : Bond n) : Bound (Real.cosh (s e.2 * weight e.2 e) • bulb c n k β t e -
      bulb c n k β t e) ((4/(side n : ℝ)^2) * bare c β) := by
    have he (x : ℝ) : x • bulb c n k β t e - bulb c n k β t e =
        (x-1) • bulb c n k β t e := by rw [sub_smul,one_smul]
    rw [he]
    refine ((lamp_bound c n k β e.2 hβ (t e.2) e).smul _).mono
      (mul_le_mul_of_nonneg_right ?_ hp)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
    refine (cosh_loss (small (hs e.2) e.2 e)).trans ?_
    rw [mul_pow]
    have h : (s e.2)^2 ≤ 16 := by nlinarith [sq_abs (s e.2),hs e.2,abs_nonneg (s e.2)]
    exact (mul_le_mul h (weight_sq e.2 e) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  refine (Bound.sum (d:=univ) fun e _ => hh e).mono ?_
  rw [sum_const,nsmul_eq_mul,card_univ,card_bond,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have := side_pos n
  field_simp
  linarith

end Harmonic
end Plaquette
