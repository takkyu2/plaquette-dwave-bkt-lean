module

public import Plaquette.Admit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single exact product limit allows an arbitrary trace estimate, including a signed mixed difference, at the end of the evolution. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology NormedSpace
variable {M : Type} [NormedRing M] [NormedAlgebra ℂ M] [NormedAlgebra ℝ M]
  {r s t c d b a : ℝ} {X Y : M}

variable [NormOneClass M] [NormedAlgebra ℚ M]
  [CompleteSpace M] {P : ℝ → M → ℝ → Prop} {K W : M}

def stride (K W : M) (s : ℝ) := (1 + s • W) * exp (s • K)

structure Propagate (P : ℝ → M → ℝ → Prop) (K W : M) (r c : ℝ) : Prop where
  scalars : ∀ (s : ℝ) (X : M), (s:ℂ) • X = s • X
  nn : 0 ≤ c
  pos : ∀ t X a, P t X a → 0 ≤ a
  free : ∀ t X a, P t X a → ∀ s : ℝ, 0 ≤ s →
    P (t+s) (exp (s • K) * X) (Real.exp (r*s)*a)
  jump : ∀ t X a, P t X a → Spent (P t) (W*X) (c*a)

omit [NormOneClass M] [NormedAlgebra ℚ M] [CompleteSpace M] in
theorem Propagate.one (h : Propagate P K W r c) (hx : P t X a) (hs : 0 ≤ s) :
    Spent (P (t+s)) (stride K W s * X) (Real.exp ((r+c)*s)*a) := by
  rw [stride,mul_assoc,add_mul,one_mul,smul_mul_assoc]
  have hu := h.free _ _ _ hx s hs
  have hh := (h.jump _ _ _ hu).scale (s:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    h.scalars] at hh
  refine ((given (h.pos _ _ _ hu) hu).plus hh).increase ?_
  have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*s)) (h.pos _ _ _ hu)
  rw [add_mul,Real.exp_add]
  linarith only [hv]

omit [NormOneClass M] [NormedAlgebra ℚ M] [CompleteSpace M] in
theorem Propagate.power (h : Propagate P K W r c) (hx : P 0 X a) (hs : 0 ≤ s) (k : ℕ) :
    Spent (P (k*s)) (stride K W s ^ k * X) (Real.exp ((r+c)*(k*s))*a) := by
  induction k with
  | zero =>
    simpa using given (h.pos _ _ _ hx) hx
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,mul_add,Real.exp_add,
      mul_comm (Real.exp ((r+c)*(k*s))),mul_assoc]
    exact ih.go (Real.exp_pos _).le (fun _ _ hp => h.one hp hs)

omit [NormedAlgebra ℂ M]  in
theorem stride_limit (K W : M) :
    Tendsto (fun n => stride K W (dt n)^n) atTop (𝓝 (exp (K+W))) := by
  apply product_limit _ (by simp [stride])
  have hw := (hasDerivAt_const (0:ℝ) (1:M)).add ((hasDerivAt_id' (0:ℝ)).smul_const W)
  have hx := hw.mul (hasDerivAt_exp_smul_const K (0:ℝ))
  simp only [zero_add,one_smul,Pi.add_apply,zero_smul,add_zero,exp_zero,one_mul,mul_one] at hx
  rw [add_comm]
  exact hx

theorem Propagate.finish (h : Propagate P K W r c) (hx : P 0 X a)
    {f : M →ₗ[ℂ] ℂ} (hc : Continuous f) (hd : 0 ≤ d)
    (hf : ∀ Y b, P 1 Y b → ‖f Y‖ ≤ b*d) :
    ‖f (exp (K+W)*X)‖ ≤ Real.exp (r+c) * a * d := by
  apply le_of_tendsto (((hc.tendsto _).comp ((stride_limit K W).mul_const X)).norm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hu := h.power hx (show 0 ≤ dt n by unfold dt;positivity) n
  rw [show (n:ℝ)*dt n = 1 by unfold dt;field_simp,mul_one] at hu
  exact hu.2 f _ hd hf

end Beads
end Plaquette
