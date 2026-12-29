module

public import Plaquette.MistAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compare the finite sums on the disk, with the same real coefficients along its diameter. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Test Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

open Pool Circuit
variable {C : Circuit n α} {π₀ : Picture n} {p q : ℝ → α → ℝ} {b₀ : α → ℝ}
  {σ : Equiv.Perm α} {i l : ℕ} {D : Coarse.Background n}

variable [DecidableEq α] (hl : C.Localized) (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m w₀ (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    (hf : Path C r a p F) (hg : Path C r a q G) (hs : Even C p r)
    (hc : ∀ y₀, |y₀| < r → C.Agrees (wireData x y w) (p y₀) (q y₀))
    (hw : shortBand n (levels d m) w) (hxy : x=y ∨ 13440000 ≤ R (x-y))

include hl ha hb he hf hg hs hc hw hxy

theorem finite (i j : ℕ) :
    ∃ t ∈ Theta.interval a, Air.Pair (window n a r) (limitCost n) 2
      (fun v => C.run a i j (p v) t 0 0)
      (fun v => C.run a i j (q v) t (Height.field x y w) (Height.offset x y w)) := by
  have hh := (wide_schedule ha.large hb.2.1).1.patch
  have hv : 6 < side n := by simp only [spanR,pow_zero,mul_one] at hh;omega
  have ht := tour ha.big hv (C.plain (p 0)) (C.higher (p 0)) (C.smooth (p 0) _)
    (fun _ hx => hl.safe ha.big hx hf.real)
    (fun _ _ => full_sym ((hs.real hf.pos).moves _ _) a i j) d
  obtain ⟨t,ht,hp⟩ := Mist.lift (x:=x) (y:=y) (w:=w) ha hb he ht
  have h₀ : (joined C a i j (F 0)).wt t = (C.mix a i j (p 0)).wt t := by rw [hf.zero];rfl
  have hu := hp hf.pos h₀ (hf.ready hl ha.big ht i j) (hg.ready hl ha.big ht i j)
    (fun z hz => hf.sym hs hz _ t i j) hw hxy (fun z hz => hf.same hg hc hz t i j)
  have hR : window n a r ≤ r := by
    have h₁ := window_safe ha hb.2.1 hf.pos
    have h₂ := mul_le_of_le_one_right (mul_pos hf.pos (zpow_pos ha.big.pos (-50:ℤ))).le
      (pow_le_one₀ (zpow_pos ha.big.pos (-10:ℤ)).le ((ha.big.power (-10)).le_one (by decide)) (n:=m))
    exact h₁.trans (h₂.trans (mul_le_of_le_one_right hf.pos.le ((ha.big.power (-50)).le_one (by decide))))
  refine ⟨t,ht,hu.congr ?_ ?_⟩
  · intro l hl
    rw [hf.line _ (hl.trans_le hR)];rfl
  intro l hl
  rw [hg.line _ (hl.trans_le hR)];rfl


end Mist
end Plaquette
