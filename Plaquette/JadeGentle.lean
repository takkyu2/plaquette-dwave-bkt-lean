module

public import Plaquette.JadePoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The original microscopic error allowance pays the two extra deletion factors at real angles. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

def reduced (F : Errors n) (θ : Bond n → ℝ) (a : ℝ) (N : ℕ) (A : Part n) :=
  (polynomial F θ N A).re * ∏ e ∈ A, (kernel a N (θ e)).re⁻¹

theorem small_enough (ha : Big a) :
    small a * rent a * Real.exp 1 ^ 2 ≤ Seed.Coat.leak := by
  have hs := small_pos ha
  have hr := rent_pos a
  have ht := ramp_large ha
  have hb : 1 ≤ Seed.boost a := one_le_zpow₀ ha.one (by decide)
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht (n:=2)) (one_le_pow₀ hb (n:=2))
  have he : Real.exp 1 ^ 2 ≤ 9 := by nlinarith [Real.exp_pos 1,Real.exp_one_lt_d9]
  unfold small Seed.Coat.leak
  have h₁ : 0 < Seed.Circuit.ramp a := zero_lt_one.trans_le ht
  have h₂ : 0 < Seed.boost a := zero_lt_one.trans_le hb
  field_simp
  linarith

theorem gentle (ha : Big a) (hF : Inputs F) (hb : Seed.Coat.budget a F) (hr : EvenAt F)
    (hn : ∀ t, (rent a)⁻¹ ≤ (kernel a N t).re) (θ : Bond n → ℝ) :
    Gentle n (reduced F θ a N) := by
  have hf := poly_factor hF θ N
  refine ⟨⟨by simp [reduced,hf.unit],?_⟩,?_⟩
  · intro A _ B _ h
    have he : (polynomial F θ N (A∪B)).re =
        (polynomial F θ N A).re * (polynomial F θ N B).re := by
      rw [hf.split A (subset_univ _) B (subset_univ _) h]
      nth_rw 1 [hr.real θ N A,hr.real θ N B]
      rw [← Complex.ofReal_mul,Complex.ofReal_re]
    rw [reduced,reduced,reduced,he,prod_union h.disjoint]
    ring
  intro A
  have hr' := rent_pos a
  have ht (e : Bond n) : 0 < (kernel a N (θ e)).re := (inv_pos.mpr hr').trans_le (hn _)
  rw [reduced,abs_mul,abs_of_pos (prod_pos fun e _ => inv_pos.mpr (ht e)),
    limit,prod_const]
  have hp := (Complex.abs_re_le_norm _).trans (poly_small ha hb θ N A)
  refine le_trans ?_ (pow_le_pow_left₀ (by have := small_pos ha; positivity) (small_enough ha) A.card)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm (A.card:ℕ) 2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul hp ?_ (prod_nonneg fun e _ => (inv_pos.mpr (ht e)).le)
    (pow_nonneg (small_pos ha).le _)
  rw [← prod_const]
  exact prod_cost (fun e _ => (inv_pos.mpr (ht e)).le) (fun e _ =>
    (inv_le_comm₀ (ht e) hr').mpr (hn _))

end Angular
end Plaquette
