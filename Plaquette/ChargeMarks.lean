module

public import Plaquette.RimForce
public import Plaquette.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! On a bond marked for an odd current projection, attach a minus sign precisely when both cells have odd particle number. Every surviving change then has odd support on both sides of the matrix element. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Net Tensor
variable {κ : Type} {n : ℕ} {p : κ → Site n → Bool} {f e : Bond n} {i j : κ}

def Moves (p : κ → Site n → Bool) (f : Bond n) (i j : κ) : Prop :=
  ∀ x, p i x = if f ∈ starAt x then !p j x else p j x

def double (p : κ → Site n → Bool) (e : Bond n) (i : κ) :=
  p i e.1 && p i (tip e)

def hit (p : κ → Site n → Bool) (e : Bond n) (i : κ) :=
  p i e.1 || p i (tip e)

def changes (p : κ → Site n → Bool) (e f : Bond n) (i j : κ) :=
  xor (decide (e = f)) (xor (double p e i) (double p e j))

def near (f : Bond n) := starAt f.1 ∪ starAt (tip f)

theorem near_card (f : Bond n) : (near f).card ≤ 8 :=
  (card_union_le ..).trans (Nat.add_le_add (stars_card _) (stars_card _))

theorem shared : e ∈ near f ↔ f ∈ starAt e.1 ∨ f ∈ starAt (tip e) := by
  simp only [near,mem_union,star_iff]
  grind

theorem double_shared (h₁ : f ∈ starAt e.1) (h₂ : f ∈ starAt (tip e)) : e = f := by
  rcases star_iff.mp h₁ with hh|hh <;> rcases star_iff.mp h₂ with hk|hk
  · exact absurd (hk.symm.trans hh) (tip_ne _)
  · exact ordered_bond hh.symm hk.symm
  · exact absurd hk.symm (reverse_impossible e f hh.symm)
  exact absurd (hk.symm.trans hh) (tip_ne _)

theorem same_steps (h : Moves p f i j) : Moves p f j i := by
  intro x
  rw [h x]
  split <;> simp

theorem symmetric_change (p : κ → Site n → Bool) (e f : Bond n) (i j : κ) :
    changes p e f i j = changes p e f j i := by
  rw [changes,changes,Bool.xor_comm (double p e i)]

theorem changes_near (h : Moves p f i j) (hc : changes p e f i j = true) : e ∈ near f := by
  rw [shared]
  by_contra! hn
  have he : e ≠ f := by rintro rfl; exact hn.1 (star_iff.mpr (.inl rfl))
  simp [changes,he,double,h e.1,h (tip e),hn] at hc

theorem changes_odd (h : Moves p f i j) (hc : changes p e f i j = true) :
    hit p e j = true := by
  by_contra hh
  have ha : p j e.1 = false := by cases hx : p j e.1 <;> simp_all [hit]
  have hb : p j (tip e) = false := by cases hx : p j (tip e) <;> simp_all [hit]
  by_cases he : e = f
  · subst e
    simp [changes,double,h f.1,h (tip f),ha,hb,star_iff] at hc
  simp only [changes,double,h e.1,h (tip e),ha,hb,he,decide_false] at hc
  split_ifs at hc <;> first | exact he (double_shared (by assumption) (by assumption)) | simp at hc

theorem active (h : Moves p f i j) (hc : changes p e f i j = true) :
    hit p e i = true ∧ hit p e j = true :=
  ⟨changes_odd (same_steps h) ((symmetric_change ..).symm.trans hc),changes_odd h hc⟩

end Odd
end Plaquette
