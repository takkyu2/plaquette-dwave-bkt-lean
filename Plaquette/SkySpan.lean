module

public import Plaquette.SkyChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum the extracted logarithms against the same geometric sequence as the real path. -/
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

variable {J : ℕ → ℕ} {v₀ : ℕ → State n}
    (c₀ : Chain a b s R J v₀ w m) (hd : 1 ≤ D.radius)
    (hs : Debit D s (radius a) b (weight a) (unitFee a) V (V/2) C)
    (hl : ∀ i < m, D.CanLift s (radius a) (J i))
    (hz : z ∈ disk (reachDisk R a m))

def spent (U : ℝ) (i : ℕ) := 2*U-2*width U i
theorem spent_succ (U : ℝ) (i : ℕ) : spent U (i+1) = spent U i + width U i := by
  unfold spent
  rw [width_succ]
  ring

include c₀ hd hs hl hz

theorem Chain.span :
    Leg D s (radius a) (weight a) (J 0) (J m) V (width V m) (spent (unitFee a) m) (spent C m)
      (total J v₀ w 0 z) (total J v₀ w m z) := by
  induction m with
  | zero =>
    simpa [width,spent] using Leg.refl D s (radius a) (weight a) (J 0) V (total J v₀ w 0 z)
  | succ m ih =>
    have hz' := c₀.nested hz
    have h₀ := c₀.setup m (by omega)
    have ht := c₀.small m (by omega)
    have c' := c₀.cut (Nat.le_succ m)
    have h₁ := c'.all.leg h₀ (c'.stretch.rule.fits h₀ ht) hd (hl _ (by omega)) (debit_band hs h₀ m)
      (fee_in_band ht _) hz'
    rw [spent_succ,spent_succ]
    have ha := (ih c' (fun i hi => hl i (by omega)) hz').trans h₁
    unfold total
    simp only [evolve,c₀.move m (by omega)]
    exact ha

theorem Chain.control :
    Leg D s (radius a) (weight a) (J 0) (J m) V (width V m) (2*unitFee a) (2*C)
      (total J v₀ w 0 z) (total J v₀ w m z) := by
  have hc : 0 ≤ C := (mul_nonneg (mul_nonneg (by norm_num) D.lossZone_pos)
    (add_nonneg hs.epos hs.vpos)).trans hs.log
  have hu := hs.epos
  exact (c₀.span hd hs hl hz).mono (sub_le_self _ (by unfold width;positivity))
    (sub_le_self _ (by unfold width;positivity))


end Coarse.Sky
end Plaquette
