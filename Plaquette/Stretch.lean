module

public import Plaquette.ScalePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A dyadic scale ratio satisfying simultaneous upper and lower power bounds. -/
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

structure Stretch (a b : ℝ) : Prop where
  big : Big a
  lower : a^(100:ℤ) ≤ b
  upper : b ≤ a^(101:ℤ)

theorem Big.dyadic (ha : Big a₀) : ∃ d : ℕ, Stretch a₀ (lengthR d) := by
  have hh : 1 ≤ a₀^(100:ℕ) := one_le_pow₀ ha.one
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ) < 2)
  refine ⟨j+1,ha,?_,?_⟩
  · simpa [lengthR,spanR,zpow_ofNat] using hj'.le
  unfold lengthR spanR
  push_cast
  rw [zpow_ofNat,pow_succ,show a₀^101 = a₀^(100:ℕ)*a₀ by exact pow_succ _ 100]
  exact mul_le_mul hj ha.two (by norm_num) (by positivity)

theorem Big.weight_large (ha : Big a₀) : 9 ≤ weight a₀ :=
  (show 9 ≤ a₀ by linarith [ha.base]).trans (ha.self.le (by decide))

theorem Big.inverse (ha : Big a₀) : Cap a₀ (weight a₀)⁻¹ (-260) := by
  rw [weight,← zpow_neg];exact ha.power _

theorem Big.zone (ha : Big a₀) (x y : Site n) (u : Winding) :
    Cap a₀ (wireData x y u).lossZone 1 := by
  refine ha.const (lossZone_pos _) ?_
  by_cases he : x=y
  · rw [he,wire_clean];norm_num
  simp [lossZone,wireData,faultsOf,he,reachFactor]
  norm_num

namespace Stretch
variable (g₀ : Stretch a₀ b)
include g₀

theorem large : 4003 ≤ b :=
  (show 4003 ≤ a₀ by linarith [g₀.big.base]).trans
    ((g₀.big.self.le (by decide : (1:ℤ) ≤ 100)).trans g₀.lower)

theorem pos : 0 < b := by linarith [g₀.large]

theorem cap : Cap a₀ b 101 := ⟨g₀.big.two,g₀.pos.le,g₀.upper⟩
theorem inv : Cap a₀ b⁻¹ (-100) := by
  refine ⟨g₀.big.two,(inv_pos.mpr g₀.pos).le,?_⟩
  rw [zpow_neg]
  exact (inv_le_inv₀ g₀.pos (zpow_pos g₀.big.pos _)).mpr g₀.lower

theorem growth : Cap a₀ (grow b) 206 :=
  (((g₀.big.const (by norm_num) (by norm_num)).mul g₀.cap).add
    (g₀.big.const (by norm_num) (by norm_num))).pow 2

theorem crowded : Cap a₀ (crowd b) 206 :=
  (((g₀.big.const (by norm_num) (by norm_num)).mul g₀.cap).add
    (g₀.big.const (by norm_num) (by norm_num))).pow 2

theorem quadratic : Cap a₀ (quadRate (weight a₀) b) 933 :=
  (((g₀.big.const (by norm_num) (by norm_num)).mul ((g₀.big.power 260).pow 2)).mul
    g₀.growth).mul g₀.crowded
end Stretch

end Choices

end Coarse
end Plaquette
