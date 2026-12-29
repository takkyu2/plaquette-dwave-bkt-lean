module

public import Plaquette.SeedAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The initial interval only needs bounds on atoms and opposite signs from a single distinguished edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}


variable {T : ℝ → ℝ} {U : ℝ → α → ℂ} {l v : ℝ}
def path (T : ℝ → ℝ) (H : Contact α) (L : α → Label n) (E : Finset α)
    (W : α → Word n) (U : ℝ → α → ℂ) (y : ℝ) := feed (T y) 0 0 H L E W (U y)

structure Tour (a : ℝ) (k : ℕ) (l v : ℝ) (T : ℝ → ℝ) (H : Contact α)
    (L : α → Label n) (E : Finset α) (W : α → Word n) (U : ℝ → α → ℂ)
    (e : α → ℕ) : Prop where
  order : l ≤ v
  band : ∀ y ∈ Set.Icc l v, T y ∈ Set.Icc a (2*a)
  root : ContinuousOn T (Set.Icc l v)
  motion : ∀ i ∈ E, ContinuousOn (fun y => U y i) (Set.Icc l v)
  book : ∀ y ∈ Set.Icc l v, Catalogue a (T y) H L E W (U y) e
  sym : ∀ y ∈ Set.Icc l v, Uniform 0 (path T H L E W U y)
  tail : ∀ y ∈ Set.Icc l v, Uniform 0 (second (T y) H L E W (U y) e)
  left : 2*phase a ≤ changeT 0 k (first (T l) L E W (U l) e)
  right : changeT 0 k (first (T v) L E W (U v) e) ≤ -(2*phase a)

theorem Tour.start (w : Tour a k l v T H L E W U e) (g : Stretch a (lengthR k))
    (z : Wide n 0 k (lengthR k)) : Feed a k T (path T H L E W U) l v := by
  have hδ (y : ℝ) (hy : y ∈ Set.Icc l v) :=
    abs_le.mp ((w.book y hy).delta g z (w.band _ hy).1 (w.band _ hy).2 (w.tail _ hy))
  have hp (y : ℝ) (hy : y ∈ Set.Icc l v) := g.big.pos.trans_le (w.band y hy).1
  refine ⟨w.order,fun y hy => (w.band _ hy).1,?_,w.sym,feed_walk w.root hp H L W w.motion,?_,?_⟩
  · exact fun y hy => (w.book y hy).all g.big (w.band _ hy).1 (w.band _ hy).2
      (by intro i x;norm_num) _ le_rfl
  · unfold path; linarith only [w.left,(hδ l ⟨le_rfl,w.order⟩).1]
  unfold path; linarith only [w.right,(hδ v ⟨w.order,le_rfl⟩).2]

end Seed
end Plaquette
