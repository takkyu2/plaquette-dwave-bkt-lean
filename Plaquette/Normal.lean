module

public import Plaquette.Flat
public import Plaquette.Upper
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Thermodynamic vanishing of the pair-angle curvature at high temperature,
uniform in the particle-number sector. The derivatives are finite-volume
equilibrium derivatives and precede the limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology

namespace Plaquette
open Net

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) {n m : ℕ} {k : Option ℕ} {β : ℝ}

theorem avg_exponential (v : Copy m → Fin 4 → P)
    (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (hh : β * budget c ≤ 1 / 1048576)
    (x y : Site n) : |avgCorr c v k β x y| ≤ 96 * (1/2 : ℝ)^R (y-x) := by
  rw [avgCorr_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun b _ => exponential_bound c hk hβ hh (v a) (v b) x y))))
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  have hc : 0 < (Fintype.card (Copy m) : ℝ) := by rw [card_copy]; positivity
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

def residual (β : ℝ) (n : ℕ) :=
  (96 / β) * ((side n : ℝ)^2 * (2*(side n : ℝ)^2 + 1)^2 * (1/2 : ℝ)^side n)

theorem residual_zero (β : ℝ) : Tendsto (residual β) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun n => (side n : ℝ)^j * (1/2 : ℝ)^side n) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one j (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 4)
  have ht := ((((h 6).const_mul 4).add ((h 4).const_mul 4)).add (h 2)).const_mul (96/β)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold residual
  ring

theorem stiffness_of_control (hk : valid (Mode n P) k) (hβ : 0 < β)
    (hh : control c n k β) (i : Bool) :
    |stiffness c n k β i| ≤ residual β n := by
  have hz := Z_pos c hk β
  have h := (Complex.abs_re_le_norm _).trans (second_bound c i hk hh)
  rw [stiffness_eq c n k β i hk,abs_mul,abs_neg,abs_inv,abs_of_pos hβ,abs_div,
    abs_of_pos hz]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hz.le)
    (inv_nonneg.mpr hβ.le)).trans_eq ?_
  rw [residual,eps,card_bond,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem stiffness_bound (hk : valid (Mode n P) k) (hβ : 0 < β)
    (hh : β * budget c ≤ 1 / 1048576) (i : Bool) :
    |stiffness c n k β i| ≤ residual β n :=
  stiffness_of_control c hk hβ (elementary_control c n k hβ.le hh) i

theorem zero_stiffness (hβ : 0 < β) (hh : β * budget c ≤ 1 / 1048576)
    (k : ℕ → Option ℕ) (hk : ∀ n, valid (Mode n P) (k n)) (i : Bool) :
    Tendsto (fun n => stiffness c n (k n) β i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => stiffness_bound c (hk n) hβ hh i)
    (residual_zero _)

theorem normal_phase (v : Copy m → Fin 4 → P) (hβ : 0 < β)
    (hh : β * budget c ≤ 1 / 1048576)
    (k : ℕ → Option ℕ) (hk : ∀ n, valid (Mode n P) (k n)) :
    (∀ (n : ℕ) (x y : Site n),
        (∀ a b, |corr c (k n) β (v a) (v b) x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
        |avgCorr c v (k n) β x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
    (∀ (n : ℕ) (i : Bool), |stiffness c n (k n) β i| ≤ residual β n) ∧
    (∀ i, Tendsto (fun n => stiffness c n (k n) β i) atTop (𝓝 0)) := by
  exact ⟨fun n x y => ⟨fun _ _ => exponential_bound c (hk n) hβ.le hh _ _ _ _,
      avg_exponential c v (hk n) hβ.le hh x y⟩,
    fun n => stiffness_bound c (hk n) hβ hh,zero_stiffness c hβ hh k hk⟩

end Plaquette
