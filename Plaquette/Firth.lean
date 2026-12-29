module

public import Plaquette.GlenGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite demands for the small-activity comparison and its shooting parameter. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Firth
open Choices Seed Glen Briar
open Harmonic Canopy Background Loam

variable {n j k l d r L N : ℕ} {X Y : Label n} {o x y z : Site n} {F G : Batch n}
    {s h a t ε δ : ℝ} {D H : Background n} {u v : Winding} {b : Bool}

variable {m K : ℕ} {E : ℝ}


structure Order (a : ℝ) (d : ℕ) (t ε : ℝ) (N l : ℕ) : Prop where
  data : ∃ δ K, Demand (levels d) t ε δ N K ∧ Zoomed a (radius a) δ N l

theorem prepare (g : Stretch a (lengthR d)) (ht : 0 < t) : ∃ ε N l, Order a d t ε N l := by
  obtain ⟨ε,δ,N,K,hc⟩ := Briar.prepare (levels d) ht
  obtain ⟨l,hl⟩ := Glen.zoom N g.big.pos g.big.radius_pos hc.pos
  exact ⟨ε,N,l,⟨δ,K,hc,hl⟩⟩

theorem Order.precision (g : Order a d t ε N l) : 0 < ε ∧ ε ≤ 1/100 := by
  obtain ⟨_,_,h,_⟩ := g.data
  exact ⟨h.cut.pos,h.cut.bound⟩

variable {T : ℝ → ℝ} {P₀ : ℝ → Batch n} {lo hi z₀ : ℝ}

def chosen (a : ℝ) (d : ℕ) (T : ℝ → ℝ) (P₀ : ℝ → Batch n) (lo hi : ℝ) (m : ℕ) (z₀ : ℝ) :=
  Selected T (radius a) (Choices.weight a) (phase a) (Choices.tiny a) (levels d)
    P₀ lo hi m z₀

def ready (a s : ℝ) (d m : ℕ) (D : Background n) (F G : Batch n) :=
  Pairing D s (radius a) (lengthR d) (Choices.weight a) (initial a) (lengthR d)
    (phase a) (Choices.tiny a) (initial a) (other a) (Choices.shift a)
    (Choices.shift a) (levels d) m F G

theorem unit (g : Stretch a (lengthR d)) (h : Works a d T P₀ lo hi m)
    (hc : chosen a d T P₀ lo hi m z₀) (hh : ready a (T z₀) d m D (P₀ z₀) G) :
    Glen.unit (T z₀) (radius a) G := by
  have hu := g.big.shift_small
  have fg := Sprig.evolve_of h hc hh (by linarith) (by linarith)
  exact (fg 0 (Nat.succ_pos _)).stable.before

end Firth
end Coarse
end Plaquette
