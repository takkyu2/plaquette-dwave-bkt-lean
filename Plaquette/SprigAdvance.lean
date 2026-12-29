module

public import Plaquette.Sprig
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Enumerate the preparation step and all successive scales on one schedule. -/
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


def times (J : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => J i

def roots (J : ℕ → ℕ) (P₀ : ℝ → Batch n) (x₀ : ℝ) : ℕ → State n
  | 0 => virgin (P₀ x₀)
  | i+1 => run J (enter (J 0) P₀) i x₀

def fit (D : Background n) (s h r V : ℝ) (J : ℕ → ℕ) (P₀ : ℝ → Batch n)
    (x₀ : ℝ) (G : Batch n) (i : ℕ) : Prop :=
  let p := roots J P₀ x₀
  let H := packets D s h (times J) p G (i+1)
  Sized s (h/2) (J i) r H (width V i) ∧
  D.Matches s (J i) ((p (i+1)).raw (J i)) H

theorem Hop.mono {L : ℝ} (g : Hop D s h j k v G C) (he : C ≤ L) : Hop D s h j k v G L :=
  { g with log := by obtain ⟨z,hz,hw⟩ := g.log; exact ⟨z,hz.trans he,hw⟩ }

variable (w : Program q h B r A M b ρ T U J P₀ l₀ u₀ m)
    (a₀ : Selected q h r T U J P₀ l₀ u₀ m x₀)
    (d₀ : Pairing D (q x₀) h B r M b T U W V C₀ C J m (P₀ x₀) G)

include w a₀ d₀

theorem start :
    Hop D (q x₀) h 0 (J 0) (virgin (P₀ x₀)) G C₀ ∧
    fit D (q x₀) h r V J P₀ x₀ G 0 := by
  have g₀ := w.warm.beginning a₀.mem
  obtain ⟨ha,hb,hc⟩ := take d₀.start (w.warm.setup _ a₀.mem) d₀.radius d₀.first g₀
    (by simp [globalFee,virgin]) d₀.initial (by rw [raw_virgin];exact d₀.relation)
  exact ⟨ha,by rw [show width V 0 = V by simp [width]];exact hb,hc⟩

theorem proceed (hi : i < m) (hf : fit D (q x₀) h r V J P₀ x₀ G i) :
    Hop D (q x₀) h (J i) (J (i+1)) (roots J P₀ x₀ (i+1))
      (packets D (q x₀) h (times J) (roots J P₀ x₀) G (i+1)) (width C i) ∧
    fit D (q x₀) h r V J P₀ x₀ G (i+1) := by
  have c := w.steps _ a₀.mem i hi
  have e := a₀.live i hi.le
  exact take (debit_band d₀.rule c i) c d₀.radius (d₀.lifts i hi) e.1
    (fee_in_band e.2 U) hf.1 hf.2

theorem ready (hi : i ≤ m) : fit D (q x₀) h r V J P₀ x₀ G i := by
  induction i with
  | zero => exact (start w a₀ d₀).2
  | succ i ih => exact (proceed w a₀ d₀ hi (ih (by omega))).2

theorem evolve_of (ht : C₀ ≤ 1) (hc : C ≤ 1/2) :
    evolve D (q x₀) h (times J) (roots J P₀ x₀) G (m+1) := by
  rintro (_|i) hi
  · exact (start w a₀ d₀).1.mono (by simpa using ht)
  have hl : i < m := by omega
  refine (proceed w a₀ d₀ hl (ready w a₀ d₀ hl.le)).1.mono ?_
  rw [width,pow_succ']
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Sprig
end Coarse
end Plaquette
