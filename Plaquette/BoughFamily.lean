module

public import Plaquette.BoughPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform convergence of derivatives of winding-zero logarithmic pressures. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

open Seed.Coat Coarse.Choices
variable {α : Type} {I : α → Prop}
  {P : ∀ n, α → ℝ → Errors n}
  {u : ℕ → α → ℝ}

def Covers (a R : ℝ) (I : α → Prop) (P : ∀ n, α → ℝ → Errors n) (n : ℕ) :=
  ∀ s, I s → ∀ t : ℝ, |t| < R*speed n → Costed a (P n s t)

def Patches (I : α → Prop) (P : ∀ n, α → ℝ → Errors n) :=
  ∀ n d, 2*d^2 < side n → 8404 ≤ d → ∀ s, I s → ∀ t, Consistent (P d s t) (P n s t)

def value (a : ℝ) (P : ∀ n, α → ℝ → Errors n) (n : ℕ) (s : α) :=
  fun t => pressure a (P n s t)

def slope (a : ℝ) (P : ∀ n, α → ℝ → Errors n) (n : ℕ) (s : α) :=
  deriv (value a P n s) 0

def Sheets (a R M : ℝ) (I : α → Prop) (P : ∀ n, α → ℝ → Errors n) (n : ℕ) :=
  ∀ s, I s → Sample (R*speed n) M (slope a P n s) (value a P n s)

theorem uniform_slope (ha : Big a) (hr : 0 < R) (hm : 0 ≤ M)
    (hp : Patches I P) (hc : ∀ᶠ n in atTop, Covers a R I P n)
    (hs : ∀ᶠ n in atTop, Sheets a R M I P n) :
    Uniform I (slope a P) := by
  have hpos := rentSum_pos a
  refine uniform (A:=2*(67232*rentSum a)+64*M/(R*ratio)^2) (by positivity) ?_
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hc.and hs)
  filter_upwards [small_speed hr,patch_size 8404,eventually_ge_atTop k] with n hn hd hkn
  intro m hnm h₂ s hI
  have hkm := hkn.trans hnm
  obtain ⟨d,hD,hl,hu⟩ := hd
  have hstep (t : ℝ) (ht : |t| < R*speed m) :
      |value a P n s t - value a P m s t| ≤ 67232*rentSum a*speed n^4 :=
    patch_cost ((hk n hkn).1 s hI t (ht.trans_le
      (mul_le_mul_of_nonneg_left (decreasing hnm) hr.le)))
      ((hk m hkm).1 s hI t ht) ha (hp n d hl hD s hI t)
      (hp m d (hl.trans_le (Nat.add_le_add_right hnm 4)) hD s hI t)
      hD hnm hl hu
  refine derivatives ((hk n hkn).2 s hI) ((hk m hkm).2 s hI) hr hm hnm h₂ hn
    (hstep 0 (by rw [abs_zero];exact mul_pos hr (speed_pos _))) (hstep _ ?_)
  rw [abs_of_pos (pow_pos (speed_pos _) 3)]
  linarith only [mul_lt_mul_of_pos_right hn (speed_pos n),
    mul_le_mul_of_nonneg_left (below h₂) hr.le,mul_pos hr (speed_pos m)]

end Bough
end Plaquette
