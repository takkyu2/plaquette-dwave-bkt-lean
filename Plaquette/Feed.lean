module

public import Plaquette.WireBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Close all scale estimates from bounds on the initial family and its single-edge quadratic term. -/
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

structure Feed (a : ℝ) (d : ℕ) (q : ℝ → ℝ) (P : ℝ → Batch n) (l u : ℝ) : Prop where
  order : l ≤ u
  root : ∀ x ∈ Set.Icc l u, a ≤ q x
  small : ∀ x ∈ Set.Icc l u, Sized (q x) (radius a) 0 (weight a) (P x) (initial a)
  sym : ∀ x ∈ Set.Icc l u, Uniform 0 (P x)
  path : Walks (Set.Icc l u) 0 P
  left : phase a ≤ changeT 0 d (P l)
  right : changeT 0 d (P u) ≤ -phase a

def Works (a : ℝ) (d : ℕ) (q : ℝ → ℝ) (P : ℝ → Batch n) (l u : ℝ) (m : ℕ) :=
  Program q (radius a) (lengthR d) (weight a) (gain a) (initial a) (lengthR d)
    (gain a) (phase a) (tiny a) (levels d) P l u m

variable (g₀ : Stretch a₀ (lengthR d)) (w : Feed a₀ d q P₀ l₀ u₀)
    (hm : 0 < m) (hb : lengthR (levels d m) ≤ side n)
include g₀ w hm hb

theorem Feed.works : Works a₀ d q P₀ l₀ u₀ m := by
  have hc := wide_schedule g₀.large hb
  have h₀ : levels d 0 = d := by simp [levels]
  exact ⟨⟨w.order,fun x hx => g₀.setup (w.root x hx) hc.1,g₀.small_path.1,g₀.small_path.2,
      w.small,w.sym,w.path,by rw [h₀]; exact w.left,by rw [h₀];exact w.right⟩,g₀.rule,
      fun x hx i hi => g₀.setup (w.root x hx) (hc.2 i hi),hm⟩

omit w hm hb in
theorem stretch_pair {u : Winding} (hb : lengthR (levels d m) ≤ side n) (hs : a₀ ≤ s)
    (hu : shortBand n (levels d m) u) (hg : Sized s (radius a₀/2) 0 (weight a₀) G (initial a₀))
    (hf : (wireData x y u).Matches s 0 F G) :
    Pairing (wireData x y u) s (radius a₀) (lengthR d) (weight a₀) (initial a₀)
      (lengthR d) (phase a₀) (tiny a₀) (initial a₀) (other a₀) (shift a₀) (shift a₀)
      (levels d) m F G :=
  wire_pairing (fun i hi => g₀.setup hs ((wide_schedule g₀.large hb).2 i hi))
    (g₀.big.pos.trans_le hs) (g₀.big.width_low hs) hu
    (g₀.start_debit hs (g₀.big.zone x y u)) (g₀.rule_debit hs (g₀.big.zone x y u)) hg hf

end Choices

end Coarse
end Plaquette
