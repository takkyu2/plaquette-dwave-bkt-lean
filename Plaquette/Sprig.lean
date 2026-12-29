module

public import Plaquette.CanopyCross
public import Plaquette.FullCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Keep the exact scalar factors and the local comparison data at each scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}


structure Hop (D : Background n) (s h : ℝ) (j k : ℕ) (v : State n)
    (G : Batch n) (C : ℝ) : Prop where
  grows : j ≤ k
  lift : D.CanLift s h j
  stable : Budget s h j k (D.tilted s h j k v G)
  quiet : Quiet j k ((Background.reference j k v).cash j)
  readout : read j G = (D.tilted s h j k v G).amount j k *
    read k ((D.tilted s h j k v G).next j k)
  log : ∃ z : ℂ, ‖z‖ ≤ C ∧ Canopy.rate j k (Background.reference j k v)
    (D.tilted s h j k v G) = Complex.exp z

theorem take (a₀ : Debit D s h b r E V W C) (c : Setup n s h j k b r ρ)
    (hd : 1 ≤ D.radius) (hl : D.CanLift s h j)
    (g : v.Live s h j r M) (he : globalFee M v.t ≤ E)
    (u : Sized s (h/2) j r G V) (f : D.Matches s j (v.raw j) G) :
    Hop D s h j k v G C ∧
    Sized s (h/2) k r ((D.tilted s h j k v G).next j k) W ∧
    D.Matches s k ((v.advance j k).raw k) ((D.tilted s h j k v G).next j k) := by
  have hb : 0 ≤ globalFee M v.t := by
    obtain ⟨q,hq⟩ := g.good
    exact add_nonneg hq.pay.base (mul_nonneg multiplierCost_pos.le (abs_nonneg _))
  have aa := a₀.lower c hb he
  obtain ⟨hn,h₁,h₂⟩ := c.biased g hl u aa.affordable f
  obtain ⟨l,hl₁,hl₂⟩ := c.cash_log g u aa.affordable D
  obtain ⟨hg,hq⟩ := Loam.budget c g hl u aa.affordable
  have hv : v.takeOut j k ≠ 0 := fun e => hn (by rw [hl₁,e,mul_zero])
  refine ⟨⟨c.wide.scale_lt.le,hl,hg,hq,h₁,l,hl₂.trans aa.log,?_⟩,
    h₂.mono aa.expense,c.lifted g hl f hd⟩
  change _ / v.takeOut j k = Complex.exp l
  rw [hl₁,mul_div_cancel_right₀ _ hv]

def packets (D : Background n) (s h : ℝ) (J : ℕ → ℕ) (p : ℕ → State n)
    (G : Batch n) : ℕ → Batch n
  | 0 => G
  | i+1 => (D.tilted s h (J i) (J (i+1)) (p i) (packets D s h J p G i)).next
      (J i) (J (i+1))

def stage (D : Background n) (s h : ℝ) (J : ℕ → ℕ) (p : ℕ → State n)
    (G : Batch n) (i : ℕ) : Plan n :=
  D.tilted s h (J i) (J (i+1)) (p i) (packets D s h J p G i)

def rootPlan (J : ℕ → ℕ) (p : ℕ → State n) (i : ℕ) :=
  Background.reference (J i) (J (i+1)) (p i)

def factor (D : Background n) (s h : ℝ) (J : ℕ → ℕ) (p : ℕ → State n)
    (G : Batch n) (i : ℕ) :=
  Canopy.rate (J i) (J (i+1)) (rootPlan J p i) (stage D s h J p G i)

def evolve (D : Background n) (s h : ℝ) (J : ℕ → ℕ) (p : ℕ → State n)
    (G : Batch n) (m : ℕ) :=
  ∀ i < m, Hop D s h (J i) (J (i+1)) (p i) (packets D s h J p G i) ((1/2:ℝ)^i)

end Sprig
end Coarse
end Plaquette
