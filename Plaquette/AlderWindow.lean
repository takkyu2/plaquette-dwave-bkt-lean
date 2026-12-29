module

public import Plaquette.Alder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform winding tests at every box large enough for the fixed precision. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Harmonic Coarse Coarse.Background Seed.Coat Seed.Circuit Filter Topology Seed.Reed
open Height hiding flat

variable {n j k l d r L N m : ℕ} {o x y : Site n} {s h a t z ε δ E : ℝ}
    {u v : Winding} {F H : Errors n} {U : Bool → Bool → Errors n}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding}


open Horizon

structure Window (n k l : ℕ) : Prop where
  short : ∀ w, Horizon.near n (twice w) → shortBand n k w
  narrow : ∀ w, Horizon.near n (twice w) → shortBand n (l+1) w

theorem narrow_event (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ w, Horizon.near n (twice w) → shortBand n (l+1) w := by
  let d := 4004+l
  have hd : 4003 ≤ Test.lengthR d := by
    have hp : d < spanR d := Nat.lt_two_pow_self
    unfold Test.lengthR
    exact_mod_cast show 4003 ≤ spanR d by unfold d at *;omega
  filter_upwards [Horizon.band hd] with n hn
  intro w hw
  have h₀ : Horizon.near n w := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw
    rw [size_twice]
    unfold size
    linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]
  have hj : l+1 ≤ levels d (depth hd n) :=
    (show l+1 ≤ levels d 0 by simp [d,levels]).trans (levels_mono _ (Nat.zero_le _))
  exact shortBand.mono (hn w h₀) hj

theorem free (n : ℕ) : Horizon.near n (twice 0) := by
  unfold Horizon.near
  rw [size_twice]
  simp [size,side]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

structure Valid (a E t z : ℝ) (k N l : ℕ) (F : Errors n) : Prop where
  window : Window n k l
  check : Marked a E t k N l F z (exactSum a)
  present : exactSum a F 0 0 0 ≠ 0

theorem close (g : Valid a E t z k N l F)
    (h : Fair a x y F H) (hd : Firth.floor N l < R (x-y))
    (hv : Horizon.near n (twice v)) :
    |relative a z F H x y v-1| ≤ 1/10 := by
  have ht := (g.check.1 x y v H (g.window.short v hv)
    (Or.inr ((le_max_right ..).trans hd.le)) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).1
  have hp := mul_ne_zero (pay_ne a z x y v) (Complex.ofReal_ne_zero.mpr g.present)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,
    cast_relative,div_div]
  exact (Gap.divide hp).mp ht

end Alder
end Plaquette
