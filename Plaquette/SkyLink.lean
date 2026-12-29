module

public import Plaquette.SkyAmount
public import Plaquette.SkyPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Couple one comparison field to the frozen trajectory and keep both extracted logarithms. -/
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

variable {W₀ X₀ C : ℝ} {D : Background n} {H : Batch n}

def Leg (D : Background n) (s h r : ℝ) (j k : ℕ) (V W X C : ℝ) (F H : Batch n) :=
  ∃ l : ℂ, ‖l‖ ≤ 4*((side n:ℝ)^2*X) ∧ read j F = Complex.exp l * read k H ∧
    ∀ G : Batch n, Sized s (h/2) j r G V → D.Matches s j F G →
      ∃ G' : Batch n, ∃ b : ℂ, ‖b‖ ≤ C ∧ read j G = Complex.exp b * Complex.exp l * read k G' ∧
        Sized s (h/2) k r G' W ∧ D.Matches s k H G'

theorem Valid.leg (c₀ : Setup n s h j k b r ρ) (g : Valid s h j r M v)
    (hs : enough b r 1 (capacity M v.t)) (hd : 1 ≤ D.radius)
    (hl : D.CanLift s h j) (ha : Debit D s h b r X₀ V W₀ C)
    (he : globalFee M v.t ≤ X₀) :
    Leg D s h r j k V W₀ X₀ C (v.raw j) ((basic j k v.F v.t).next j k) := by
  obtain ⟨l,hh,hu⟩ := g.size c₀ hs
  have h₁ := c₀.exact g.good g.sym.even (t:=v.t)
    (g.ready.imp_left (fun hz => by rw [hz,Complex.ofReal_zero])) hs
  refine ⟨l,hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by norm_num)),?_,?_⟩
  · rw [← hh]
    exact read_step h₁.2
  intro G hg hm
  have hn : 0 ≤ globalFee M v.t :=
    add_nonneg g.good.base (mul_nonneg multiplierCost_pos.le (abs_nonneg _))
  have aa := ha.lower c₀ hn he
  obtain ⟨_,h₂,h₃⟩ := g.biased c₀ hl hg aa.affordable hm
  obtain ⟨z,h₄,h₅⟩ := g.cash_log c₀ hg aa.affordable D
  exact ⟨_,z,h₅.trans aa.log,by rw [h₂,h₄,hh],h₃.mono aa.expense,
    Valid.follows c₀ hl hm hd⟩

theorem Cloud.leg (c₀ : Setup n s h j k b r ρ) (hc : Cloud s h j r M R v w)
    (hs : enough b r 1 (capacity M v.t)) (hd : 1 ≤ D.radius)
    (hl : D.CanLift s h j) (ha : Debit D s h b r X₀ V W₀ C)
    (he : globalFee M v.t ≤ X₀) (hz : z ∈ disk R) :
    Leg D s h r j k V W₀ X₀ C ((withBatch v (w z)).raw j)
      ((withBatch (v.advance j k) (following j k v w z)).raw k) := by
  have ht := hc.atPoint z hz
  have hu := ht.leg c₀ hs hd hl ha he
  rw [frozen (ht.round c₀) _ (changeT j k v.F)] at hu
  exact hu


end Coarse.Sky
end Plaquette
