module

public import Plaquette.Reed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The same finite frequency cutoffs and interpolation parameter work for all grids. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
namespace Reed
open Harmonic Coarse.Background Coarse.Choices Coarse.Firth Coarse.Glen Circuit Filter Topology

variable {n j k l d r L N m : ℕ} {X Y : Label n} {o x y : Site n}
    {s h a t z ε δ E : ℝ} {D : Background n} {u v : Winding} {b : Bool}
    {α : Type} {C : Circuit n α} {f g : α → ℝ}
    {X₀ Y₀ : Bool → Site n} {w : Bool → Bool → Winding} {G : Bool → Bool → α → ℝ}


structure Grid (C : Circuit n α) (a : ℝ) (k N l : ℕ) (f : α → ℝ)
    (X₀ Y₀ : Bool → Site n) (w : Bool → Bool → Winding)
    (G : Bool → Bool → α → ℝ) : Prop where
  distant : Canopy.distant (Firth.floor N l) X₀ Y₀
  short : ∀ i j, shortBand n k (w i j)
  narrow : ∀ i j, shortBand n (l+1) (w i j)
  ok : ∀ i j, C.Budget a (G i j)
  same : ∀ i j, C.Agrees (Briar.board X₀ Y₀ w i j) f (G i j)
  rows : ∀ i, C.Agrees (apartFrom (Y₀ i) (Y₀ (!i))) (G i i) (G i (!i))
  cols : ∀ i, C.Agrees (apartFrom (X₀ i) (X₀ (!i))) (G i i) (G (!i) i)

abbrev Amount (n : ℕ) (α : Type) := (α → ℝ) → Site n → Site n → Winding → ℂ

def Test (C : Circuit n α) (a E t : ℝ) (k N l : ℕ) (f : α → ℝ) (X : Amount n α) (Y : ℂ) :=
  C.Compares a E k f X Y ∧
  ∀ X₀ Y₀ w G, Grid C a k N l f X₀ Y₀ w G →
    det t (fun i j => X (G i j) (X₀ i) (Y₀ j) (w i j)) Y

open Pool

theorem start [DecidableEq α] (h : C.Localized) (ha : Stretch a (lengthR d))
    (ho : Firth.Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε)
    (hf : C.Budget a f) (hp : C.Ensemble f) (i j : ℕ) :
    ∃ z ∈ Theta.interval a, Test C a E t (levels d m) N l f
      (fun g x y v => C.run a i j g z (Height.field x y v) (offset x y v)) (C.run a i j f z 0 0) := by
  have hh := (wide_schedule ha.large hb.2.1).1.patch
  have hv : 6 < side n := by simp only [spanR,pow_zero,mul_one] at hh;omega
  have ht := tour ha.big hv (C.plain f) (C.higher f) (C.smooth f _)
    (fun _ hx => h.safe ha.big hx hf) (fun _ _ => full_sym (hp.moves _ _) a i j) d
  obtain ⟨z,hz,⟨h₁,h₂⟩,h₃⟩ := Firth.simultaneous ht ha ho hb he
  have hn : C.run a i j f z 0 0 ≠ 0 := h₁
  refine ⟨z,hz,?_,?_⟩
  · intro x y w g hw hxy hg hs
    have h₄ := h₂ x y w _ hw hxy
      (Pool.ready ha.big hz (h.safe ha.big hz hg) (C.plain g) i j) (hs.full z a i j)
    exact ⟨(Gap.divide hn).mpr h₄.1,fun hy => (Gap.divide hn).mpr (h₄.2 hy)⟩
  intro X₀ Y₀ w G hq
  refine (det.div hn).mpr (h₃ X₀ Y₀ w (fun r s => (C.mix a i j (G r s)).wt z) ?_)
  exact ⟨hq.distant,hq.short,hq.narrow,
    (fun r s => Pool.ready ha.big hz (h.safe ha.big hz (hq.ok r s)) (C.plain (G r s)) i j),
    (fun r s => (hq.same r s).full z a i j),fun r => (hq.rows r).full z a i j,
    fun r => (hq.cols r).full z a i j⟩

end Reed
end Seed
end Plaquette
