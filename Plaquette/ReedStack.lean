module

public import Plaquette.ReedPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Undo the transform with the common normalization of the four sources. -/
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


theorem stack [DecidableEq α] (h : C.Localized) (ha : Stretch a (lengthR d))
    (ho : Firth.Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε)
    (hf : C.Budget a f) (hp : C.Ensemble f) (i : ℕ) :
    ∃ z ∈ Theta.interval a, Tied C a E t (levels d m) N l f z (C.stack a i z) := by
  obtain ⟨z,hz,hs,hr⟩ := first h ha ho hb he hf hp i
  obtain ⟨c,_,ht⟩ := undo (α:=α) (i:=i) n ha.big hz
  refine ⟨z,hz,?_,?_⟩
  · intro x y v g hw hxy hg hd
    obtain ⟨h₁,h₂⟩ := hs x y v g hw hxy hg hd
    dsimp only
    rw [ht,ht,pay_zero,mul_one,(nothing (0:Site n)).1,(nothing (0:Site n)).2,← mul_assoc _ c,
      mul_comm _ c]
    exact ⟨h₁.scale _,fun h => (h₂ h).scale _⟩
  intro X₀ Y₀ w G hq
  have eq (g : α → ℝ) (x y : Site n) (v : Winding) :
      C.stack a i z g x y v / Circuit.pay a z x y v =
      c*C.infinite a i g z (Height.field x y v) (offset x y v) := by
    rw [ht,mul_right_comm,mul_div_cancel_right₀ _ (pay_ne _ _ _ _ _)]
  simp only [eq]
  rw [ht,pay_zero,mul_one,(nothing (0:Site n)).1,(nothing (0:Site n)).2]
  exact (hr X₀ Y₀ w G hq).mul c

theorem Tied.pass {r : ℕ → ℝ} (hu : Draw a z r) (ha : Big a)
    {F : ℕ → Amount n α} {Y : Amount n α}
    (h : ∀ i, Tied C a E t k N l f (r i) (F i))
    (ht : ∀ g x y w, Tendsto (fun i => F i g x y w) atTop (𝓝 (Y g x y w))) :
    Tied C a E t k N l f z Y := by
  refine ⟨hu.test ha (fun i => (h i).1) ht,?_⟩
  intro X₀ Y₀ w G hq
  refine det.pass (fun i => (h i).2 X₀ Y₀ w G hq) ?_ (ht f 0 0 0)
  intro i j
  exact (ht _ _ _ _).div (hu.pay ha _ _ _) (pay_ne _ _ _ _ _)

theorem fixed [DecidableEq α] {V : α → Current n} (h : C.Localized)
    (ha : Stretch a (lengthR d)) (ho : Firth.Order a d t ε N l)
    (hb : Calibrated n d m u (Choices.tiny a) (other a) E) (he : E ≤ ε)
    (hf : C.Budget a f) (hp : C.Ensemble f) (hv : C.Gives V) :
    ∃ z ∈ Theta.interval a, Tied C a E t (levels d m) N l f z
      (fun g x y w => (C.sums a V g x y w:ℂ)) := by
  obtain ⟨z,v,e,hz,ht,hk⟩ := pick (stack h ha ho hb he hf hp)
  exact ⟨z,hz.target,Tied.pass hz ha.big hk (hv.converge hz ha.big ht)⟩

end Reed
end Seed
end Plaquette
