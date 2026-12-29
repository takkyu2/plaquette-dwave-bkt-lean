module

public import Plaquette.VeilRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both types of discarded electronic currents remain negligible after multiplication by area. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

def leak (p : ℝ) (n : ℕ) := Odd.prefactor p * (Veil.loss n + Veil.cap ^ side n)

theorem leak_pos (p : ℝ) (n : ℕ) : 0 ≤ leak p n := by
  have := Veil.loss_pos n
  have := Veil.cap_pos
  unfold leak Odd.prefactor least
  positivity

theorem spill (i : ℕ) :
    Tendsto (fun n => (side n : ℝ)^i * Veil.volume n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (i+2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp (show Tendsto side atTop atTop from tendsto_add_atTop_nat 4)
  have hh := h.const_mul (4 * Seed.Coat.leak)
  rw [mul_zero] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply,Veil.volume,card_bond,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    div_pow,one_pow,pow_add]
  ring

theorem goes_away (p : ℝ) (i : ℕ) :
    Tendsto (fun n => (side n:ℝ)^i * leak p n) atTop (𝓝 0) := by
  have h : Tendsto Veil.volume atTop (𝓝 0) := by simpa using spill 0
  have hh : Tendsto (fun n => (side n:ℝ)^i * Veil.loss n) atTop (𝓝 0) := by
    have hp := (spill i).mul h.rexp
    rw [zero_mul] at hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => mul_nonneg (by positivity) (Veil.loss_pos n)) ?_
    intro n
    dsimp only
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Veil.volume n))
      (Real.exp_pos (Veil.volume n)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ht
    unfold Veil.loss
    linarith
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one i Veil.cap_pos.le Veil.cap_lt).comp
    (show Tendsto side atTop atTop from tendsto_add_atTop_nat 4)
  have he := (hh.add ht).const_mul (Odd.prefactor p)
  rw [add_zero,mul_zero] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply,leak]
  ring

end Horizon
end Plaquette
