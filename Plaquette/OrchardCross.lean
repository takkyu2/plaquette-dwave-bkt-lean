module

public import Plaquette.OrchardParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Local agreement on two sets implies a small four-term determinant. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


open Coarse.Loam

def crossPrice (N : ℕ) :=
  let r := 2 * total N * total N
  let q := Real.exp N * Real.exp N
  2 * (2 * r * r) * (2 * q * q)

theorem cross {a b c d : α → ℂ} {N : ℕ} (hw : live G w D)
    (ha : live G a D) (hb : live G b D) (hc : live G c D) (hd : live G d D)
    (hδ : 0 ≤ δ) (hA : A ⊆ D) (hB : B ⊆ D \ A)
    (hnA : A.card ≤ N) (hnB : B.card ≤ N)
    (fa : ∀ x ∈ D, x ∉ A → x ∉ B → a x = w x)
    (fb : ∀ x ∈ D, x ∉ A → x ∉ B → b x = w x)
    (fc : ∀ x ∈ D, x ∉ A → x ∉ B → c x = w x)
    (fd : ∀ x ∈ D, x ∉ A → x ∉ B → d x = w x)
    (hr : ∀ x ∈ A, agree G D K δ a b m x ∧ agree G D K δ d c m x)
    (hs : ∀ x ∈ B, agree G D K δ a c m x ∧ agree G D K δ d b m x) :
    Dual (bill K δ m) (ratio G D w a * ratio G D w d)
      (ratio G D w b * ratio G D w c) (crossPrice N) := by
  rw [split ha fa,split hb fb,split hc fc,split hd fd]
  have r := dual_up ha hb hδ (Subset.refl _) hA hnA (fun x hx => (hr x hx).1)
  have t := dual_up hd hc hδ (Subset.refl _) hA hnA (fun x hx => (hr x hx).2)
  have q := dual_up ha hc hδ sdiff_subset hB hnB (fun x hx => (hs x hx).1)
  have z := dual_up hd hb hδ sdiff_subset hB hnB (fun x hx => (hs x hx).2)
  have e : 0 ≤ bill K δ m := by unfold bill residual; positivity
  have g := Dual.same e (common_le hw hA (hB.trans sdiff_subset) hnA hnB)
  have h := ((r.mul t).mul (q.mul z)).mul (g.mul g)
  unfold crossPrice
  dsimp only
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

end Orchard
end Polymer
end Plaquette
