module

public import Plaquette.LateCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A small calculus of explicit integer powers for the many scale constants. -/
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

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}


namespace Choices
open Harmonic Background
variable {a₀ f g : ℝ} {p₁ p₂ : ℤ}

structure Cap (a f : ℝ) (p : ℤ) : Prop where
  two : 2 ≤ a
  pos : 0 ≤ f
  bound : f ≤ a^p

namespace Cap

variable (hf : Cap a₀ f p₁) (hg : Cap a₀ g p₂)

include hf
theorem one : 1 ≤ a₀ := by linarith [hf.two]
theorem base : 0 < a₀ := by linarith [hf.two]

theorem lower (h : 0 ≤ g) (he : g ≤ f) : Cap a₀ g p₁ := ⟨hf.two,h,he.trans hf.bound⟩

theorem le (h : p₁ ≤ p₂) : f ≤ a₀^p₂ := hf.bound.trans (zpow_le_zpow_right₀ hf.one h)

theorem raise (h : p₁ ≤ p₂) : Cap a₀ f p₂ := ⟨hf.two,hf.pos,hf.le h⟩

theorem le_one (h : p₁ ≤ 0) : f ≤ 1 := (hf.le h).trans (zpow_zero _).le

theorem pow (m : ℕ) : Cap a₀ (f^m) (p₁*(m:ℤ)) := by
  refine ⟨hf.two,pow_nonneg hf.pos _,?_⟩
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ hf.pos hf.bound _

theorem half (h : p₁+1 ≤ p₂) : f ≤ (a₀^p₂)/2 := by
  rw [le_div_iff₀ (by norm_num)]
  have hh := hf.le (show p₁ ≤ p₂ by omega)
  have ht := mul_le_mul hf.bound hf.two (by norm_num) (hf.pos.trans hf.bound)
  rw [← zpow_add_one₀ hf.base.ne'] at ht
  exact ht.trans (zpow_le_zpow_right₀ hf.one h)

include hg
theorem mul : Cap a₀ (f*g) (p₁+p₂) := by
  refine ⟨hf.two,mul_nonneg hf.pos hg.pos,?_⟩
  rw [zpow_add₀ hf.base.ne']
  exact mul_le_mul hf.bound hg.bound hg.pos (hf.pos.trans hf.bound)

theorem add : Cap a₀ (f+g) (max p₁ p₂ + 1) := by
  refine ⟨hf.two,add_nonneg hf.pos hg.pos,?_⟩
  rw [zpow_add_one₀ hf.base.ne']
  apply le_trans (b:=a₀^(max p₁ p₂)*2)
  · rw [mul_two]
    exact add_le_add (hf.le (le_max_left ..)) (hg.le (le_max_right ..))
  exact mul_le_mul_of_nonneg_left hf.two (hf.pos.trans (hf.le (le_max_left ..)))

end Cap

def mega : ℝ := max (10^40) (12*Real.exp 8194)
def Big (a : ℝ) := mega ≤ a

namespace Big
variable (ha : Big a₀)
include ha
theorem base : 10^40 ≤ a₀ := (le_max_left ..).trans ha
theorem two : 2 ≤ a₀ := by linarith [ha.base]
theorem one : 1 ≤ a₀ := by linarith [ha.two]
theorem pos : 0 < a₀ := by linarith [ha.two]
theorem const (h : 0 ≤ f) (he : f ≤ 10^40) : Cap a₀ f 1 :=
  ⟨ha.two,h,(he.trans ha.base).trans (zpow_one _).symm.le⟩
theorem power (p : ℤ) : Cap a₀ (a₀^p) p :=
  ⟨ha.two,(zpow_pos ha.pos _).le,le_rfl⟩
end Big

end Choices

end Coarse
end Plaquette
