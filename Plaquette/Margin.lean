module

public import Plaquette.GasEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Label geometry in the periodic maximum distance and propagation of exact support. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


abbrev Label (n : ℕ) := Finset (Site n)

def Far (d : ℕ) (X Y : Label n) :=
  ∀ x ∈ X, ∀ y ∈ Y, d < R (x-y)

def Near (X : Label n) (a : ℕ) (x : Site n) := ∃ u ∈ X, R (x-u) ≤ a
def Lives (X : Label n) (a : ℕ) (f : Face n) := ∀ x, f x ≠ 0 → Near X a x
def Reaches (X : Label n) (a : ℕ) (I : Flow n) := ∀ i, Lives X a (I i)

variable {a b c d : ℕ} {X Y : Label n} {f g : Face n} {x y : Site n}

theorem reverse_dist (x y : Site n) : R (x-y) = R (y-x) := by rw [← R_neg,neg_sub]

theorem chain_dist (x y z : Site n) : R (x-z) ≤ R (x-y) + R (y-z) := by
  have h := triangle (x-y) (z-y)
  rw [sub_sub_sub_cancel_right,reverse_dist z y] at h
  exact h

theorem Far.symm (h : Far d X Y) : Far d Y X := by
  intro x hx y hy
  rw [reverse_dist]
  exact h _ hy _ hx

theorem Far.le (h : Far d X Y) (he : c ≤ d) : Far c X Y :=
  fun _ hx _ hy => lt_of_le_of_lt he (h _ hx _ hy)

theorem Far.separate (h : Far d X Y) (he : a+b+c ≤ d) (hx : Near X a x)
    (hy : Near Y b y) : c < R (x-y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  rw [reverse_dist] at hx
  specialize h u hu v hv
  have h₁ := chain_dist u x v
  have h₂ := chain_dist x y v
  omega

theorem Near.chain (hx : Near X a x) (h : R (y-x) ≤ b) : Near X (a+b) y := by
  obtain ⟨u,hu,hr⟩ := hx
  exact ⟨u,hu,(chain_dist y x u).trans (by omega)⟩

theorem Near.mono (h : Near X a x) (ha : a ≤ b) (hy : X ⊆ Y) : Near Y b x := by
  obtain ⟨u,hu,hr⟩ := h
  exact ⟨u,hy hu,hr.trans ha⟩

theorem Lives.mono (h : Lives X a f) (ha : a ≤ b) (hy : X ⊆ Y) : Lives Y b f :=
  fun _ hx => (h _ hx).mono ha hy

theorem Lives.add (h : Lives X a f) (k : Lives X a g) : Lives X a (f+g) := by
  intro x hx
  by_cases hv : f x = 0
  · rw [Pi.add_apply,hv,zero_add] at hx
    exact k _ hx
  exact h _ hv

theorem Lives.sub (h : Lives X a f) (k : Lives X a g) : Lives X a (f-g) := by
  intro x hx
  by_cases hv : f x = 0
  · exact k _ (fun hz => hx (by rw [Pi.sub_apply,hv,hz,sub_zero]))
  exact h _ hv

theorem Lives.smul (h : Lives X a f) (r : ℝ) : Lives X a (r • f) :=
  fun _ hx => h _ (fun hv => hx (by rw [Pi.smul_apply,hv,smul_zero]))

theorem Lives.dot (h : Lives X a f) (k : Lives Y b g) (hd : Far d X Y) (he : a+b ≤ d) :
    f ⬝ᵥ g = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases hf : f x = 0
  · rw [hf,zero_mul]
  by_cases hg : g x = 0
  · rw [hg,mul_zero]
  have hh := hd.separate (c:=0) (by omega) (h x hf) (k x hg)
  rw [sub_self,R_zero] at hh
  exact absurd hh (Nat.lt_irrefl _)

theorem Localized.entry {C : Op n} (h : Localized a C) (x y : Site n)
    (he : a < R (x-y)) : C x y = 0 := by
  have ht := h (dot_within y) x (by omega)
  simpa [dot,mulVec_single_one] using ht

theorem Lives.act {C : Op n} (h : Lives X a f) (hc : Localized b C) :
    Lives X (a+b) (C *ᵥ f) := by
  intro x hx
  by_contra hv
  apply hx
  refine sum_eq_zero fun y _ => ?_
  by_cases hf : f y = 0
  · rw [hf,mul_zero]
  have hn : b < R (x-y) := not_le.mp (fun he => hv ((h y hf).chain he))
  change C x y * f y = 0
  rw [hc.entry _ _ hn,zero_mul]

theorem Lives.bil {C : Op n} (h : Lives X a f) (k : Lives Y b g) (hd : Far d X Y)
    (hc : Localized c C) (he : a+b+c ≤ d) : bil C f g = 0 :=
  h.dot (k.act hc) hd (by omega)

end Height
end Plaquette
