module

public import Plaquette.BasePlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sufficient scale inequalities and the linear gain on each polymer. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


structure Setup (n : ℕ) (s h : ℝ) (j k : ℕ) (b r ρ : ℝ) : Prop where
  wide : Wide n j k b
  root : 0 < s
  pos : 0 < h
  small : h ≤ 1
  heavy : 9 ≤ r
  tiny : 36*Real.exp 1*token h b^2 ≤ 1
  short : lossRest b s h ≤ ρ
  large : r⁻¹ ≤ ρ
  weak : ρ ≤ 1

def shrinkRate (j : ℕ) (ρ : ℝ) (q : Label n → ℝ) (X : Label n) :=
  if tiles j X ≤ 1 then ρ*q X else q X

def EvenAt (j : ℕ) (F : Batch n) := ∀ X ∈ labels n j, Balanced (F X)

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)

include c

theorem Setup.fit : spanR j ≤ side n :=
  (span_mono c.wide.scale_lt.le).trans c.wide.fits

theorem Setup.one : 1 ≤ r := by linarith [c.heavy]
theorem Setup.rpos : 0 < r := zero_lt_one.trans_le c.one
theorem Setup.gain : 0 < ρ := (inv_pos.mpr c.rpos).trans_le c.large

theorem Setup.save (a : Rates s h j r F q M) (he : EvenAt j F) (hx : X ∈ labels n j) :
    Good s h k X (Coarse.save j k F X) (shrinkRate j ρ q X) := by
  have g := a.good X hx
  have e := g.heat c.wide.scale_lt.le
  rw [Coarse.save,shrinkRate]
  split
  · rename_i ht
    apply good_average (mem_labels.mp hx).1
    intro o ho
    exact ⟨e.on.rest ho,(g.cost.rest (he X hx) c.wide.toZoom c.pos c.small c.root
      (small_of_tiles ht ho)).mono (mul_le_mul_of_nonneg_right c.short g.cost.nonneg)⟩
  exact e

theorem Setup.shrink_paid (hx : X ∈ labels n j) (hp : 0 ≤ q X) :
    paidRate k r id (shrinkRate j ρ q) X ≤ ρ * paidRate j r id q X := by
  simp only [paidRate,id_eq,shrinkRate]
  split
  · rename_i ht
    rw [small_charge ht,small_charge ((tiles_le c.wide.scale_lt.le (Subset.refl _)).trans ht)]
    simp
  rename_i ht
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  have hw := c.wide.large_save hx (by omega) c.one
  calc
    _ = r⁻¹ * (r * charge k r X) := (inv_mul_cancel_left₀ c.rpos.ne' _).symm
    _ ≤ _ := mul_le_mul c.large hw (mul_nonneg c.rpos.le (charge_pos c.one _ _).le) c.gain.le

end Coarse
end Plaquette
