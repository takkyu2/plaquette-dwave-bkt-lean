module

public import Plaquette.SkyCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A nested disk for each scale. The same radius covers all comparison insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {η : ℝ} {w : ℂ → Batch n}

open Choices Scale
variable {W₀ X₀ Y₀ C C₀ : ℝ} {D : Background n} {H B : Batch n}

variable {J : ℕ → ℕ} {v₀ : ℕ → State n} {X₁ : ℕ → ℂ → Batch n}

def evolve (J : ℕ → ℕ) (v₀ : ℕ → State n) (w : ℂ → Batch n) : ℕ → ℂ → Batch n
  | 0 => w
  | i+1 => following (J i) (J (i+1)) (v₀ i) (evolve J v₀ w i)

def total (J : ℕ → ℕ) (v₀ : ℕ → State n) (w : ℂ → Batch n) (i : ℕ) (z : ℂ) :=
  (withBatch (v₀ i) (evolve J v₀ w i z)).raw (J i)

def reachDisk (R a : ℝ) (i : ℕ) := R * late a ^ i

structure Chain (a b s R : ℝ) (J : ℕ → ℕ) (v₀ : ℕ → State n)
    (w : ℂ → Batch n) (m : ℕ) : Prop where
  start : Cloud s (radius a) (J 0) (weight a) (tiny a) R (v₀ 0) w
  stretch : Stretch a b
  setup : ∀ i < m, Setup n s (radius a) (J i) (J (i+1)) b (weight a) (gain a)
  live : ∀ i ≤ m, (v₀ i).Live s (radius a) (J i) (weight a) (width (tiny a) i)
  small : ∀ i ≤ m, |(v₀ i).t| ≤ width (phase a) i
  move : ∀ i < m, v₀ (i+1) = (v₀ i).advance (J i) (J (i+1))

theorem Chain.cut (c : Chain a b s R J v₀ w m) (hd : d ≤ m) :
    Chain a b s R J v₀ w d :=
  ⟨c.start,c.stretch,fun _ hi => c.setup _ (lt_of_lt_of_le hi hd),
    fun _ hi => c.live _ (hi.trans hd),fun _ hi => c.small _ (hi.trans hd),
    fun _ hi => c.move _ (lt_of_lt_of_le hi hd)⟩

theorem Chain.nested (c : Chain a b s R J v₀ w (m+1)) :
    disk (reachDisk R a (m+1)) ⊆ disk (reachDisk R a m) := by
  rw [reachDisk,pow_succ,← mul_assoc]
  apply shrink
  · exact mul_pos c.start.radius (pow_pos (zpow_pos c.stretch.big.pos _) _)
  exact (c.stretch.big.power (-10)).le_one (by decide)

theorem Chain.all (c : Chain a b s R J v₀ w m) :
    Cloud s (radius a) (J m) (weight a) (width (tiny a) m) (reachDisk R a m)
      (v₀ m) (evolve J v₀ w m) := by
  induction m with
  | zero => simpa [width,reachDisk,evolve] using c.start
  | succ m ih =>
    have ht := c.small m (by omega)
    have h₀ := c.setup m (by omega)
    rw [evolve,c.move m (by omega),reachDisk,pow_succ,← mul_assoc]
    exact (ih (c.cut (by omega))).advance h₀ (c.stretch.rule.fits h₀ ht)
      (c.live m (by omega)) (zpow_pos c.stretch.big.pos (-10:ℤ))
      ((c.stretch.big.power (-10)).le_one (by decide)) (next_price c.stretch m ht)


end Coarse.Sky
end Plaquette
