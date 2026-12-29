module

public import Plaquette.Warm
public import Plaquette.TerminalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A reference shooting problem and data for a possibly biased second integral. -/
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

def bill (J : ℕ → ℕ) (P₀ : ℝ → Batch n) (x : ℝ) (m : ℕ) :=
  (virgin (P₀ x)).takeOut 0 (J 0) * ∏ i ∈ range m, rate J (enter (J 0) P₀) x i

structure Program (q : ℝ → ℝ) (h B r A M b ρ T U : ℝ) (J : ℕ → ℕ) (P₀ : ℝ → Batch n)
    (l u : ℝ) (m : ℕ) : Prop where
  warm : Warm q h B r A M T U (J 0) P₀ l u
  rule : Rule h b r ρ T U
  steps : Schedule n q h J b r ρ l u m
  depth : 0 < m

structure Selected (q : ℝ → ℝ) (h r T U : ℝ) (J : ℕ → ℕ) (P₀ : ℝ → Batch n)
    (l u : ℝ) (m : ℕ) (x : ℝ) : Prop where
  mem : x ∈ Set.Icc l u
  terminal : (run J (enter (J 0) P₀) m x).t = 0
  live : ∀ i ≤ m, InBand q h r T U J (enter (J 0) P₀) i x

structure Pairing (D : Background n) (s h B r M b T U W V C₀ C : ℝ)
    (J : ℕ → ℕ) (m : ℕ) (F G : Batch n) : Prop where
  radius : 1 ≤ D.radius
  start : Debit D s h B r M W V C₀
  rule : Debit D s h b r (U+multiplierCost*T) V (V/2) C
  first : D.CanLift s h 0
  lifts : ∀ i < m, D.CanLift s h (J i)
  initial : Sized s (h/2) 0 r G W
  relation : D.Matches s 0 F G

def ends (n k m : ℕ) (U E : ℝ) := (side n:ℝ)^2 * width U m ≤ lengthR k^2 * E

variable (w : Program q h B r A M b ρ T U J P₀ l₀ u₀ m)
    (a₀ : Selected q h r T U J P₀ l₀ u₀ m x₀)
    (d₀ : Pairing D (q x₀) h B r M b T U W V C₀ C J m (P₀ x₀) G)

include w
theorem Program.choose :
    ∃ x, Selected q h r T U J P₀ l₀ u₀ m x := by
  obtain ⟨x,hx,hj,hv⟩ := w.warm.start.choose w.rule w.steps
  exact ⟨x,hx,hj,hv⟩

include a₀

theorem Program.clear (he : ends n (J m) m U E) (hl : E ≤ 1) :
    bill J P₀ x₀ m ≠ 0 ∧ ∃ u : ℂ, ‖u-1‖ ≤ 2*E ∧ read 0 (P₀ x₀) = bill J P₀ x₀ m * u := by
  obtain ⟨hn,hh⟩ := w.warm.read a₀.mem
  obtain ⟨hp,ha⟩ := run_eval w.rule (w.steps _ a₀.mem) a₀.live
  refine ⟨mul_ne_zero hn hp,_,run_end (w.steps _ a₀.mem) a₀.live w.depth a₀.terminal he hl,?_⟩
  rw [hh,ha,bill,mul_assoc]

include d₀

theorem Program.biased (he : ends n (J m) m V E) (hl : E ≤ 1) :
    ∃ l u : ℂ, ‖l‖ ≤ C₀+2*C ∧ ‖u-1‖ ≤ 2*E ∧
      read 0 G = Complex.exp l * bill J P₀ x₀ m * u := by
  have g₀ := w.warm.beginning a₀.mem
  obtain ⟨P₁,z,hz,hh,hv,hm⟩ := d₀.start.step (w.warm.setup _ a₀.mem) d₀.radius
    d₀.first g₀ (by simp [globalFee,virgin]) d₀.initial (by rw [raw_virgin]; exact d₀.relation)
  obtain ⟨l,u,hl',hu,hf⟩ := debit_end d₀.radius d₀.rule (w.steps _ a₀.mem) d₀.lifts
    a₀.live hv hm w.depth he hl
  refine ⟨z+l,u,(norm_add_le ..).trans (add_le_add hz hl'),hu,?_⟩
  rw [hh,hf,bill,Complex.exp_add]
  ring

end Coarse
end Plaquette
