module

public import Plaquette.Dress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact normalization and regrouping, including recoloring and two different contact relations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommRing R] [Algebra ℂ R]
    {f : Finset α → R} {u : α → R} {w : α → ℂ}

variable {β : Type} [DecidableEq β] {H : Contact β} {p : α → β} {S T : Finset β}

omit [DecidableEq α] in
theorem gas_algebra (G : Contact α) (w : α → ℂ) (A : Finset α) :
    gas G (fun x => algebraMap ℂ R (w x)) A = algebraMap ℂ R (gas G w A) := by
  rw [gas,gas,map_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : Fits G U <;> simp [term,h]

theorem Factor.remove (h : Factor G D f)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (hp : press p (fun x => f {x}) D =
      press p (u+fun x => algebraMap ℂ R (w x)) D)
    (hn : gas G w D ≠ 0) :
    total f D = gas G w D • total (Polymer.dressed G D w (Polymer.renew G f u)) D := by
  rw [h.extract he hp,dressed_total hn]
  refine sum_congr rfl fun _ _ => ?_
  rw [gas_algebra,Algebra.smul_def]


variable {γ : Type} [DecidableEq γ] {J : Contact γ} {K : Contact α}
    {l : Finset α → γ} {Z : Finset γ}

def packUp (K : Contact α) (D : Finset α) (l : Finset α → γ) (f : Finset α → R) :=
  press l f (zones K D)

omit [DecidableEq β] [Algebra ℂ R] in
theorem Factor.assemble (h : Factor K D f)
    (hm : ∀ A ∈ zones K D, l A ∈ Z)
    (hc : ∀ A ∈ zones K D, ∀ B ∈ zones K D, (groups K).hit A B ↔ J.hit (l A) (l B)) :
    total f D = gas J (packUp K D l f) Z := by
  rw [h.collect,gas_press hc hm]
  rfl

theorem Factor.step (h : Factor G D f)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y ↔ H.hit (p x) (p y))
    (hp : press p (fun x => f {x}) D =
      press p (u+fun x => algebraMap ℂ R (w x)) D)
    (hn : gas G w D ≠ 0)
    (hk : ∀ x ∈ D, ∀ y ∈ D, G.hit x y → K.hit x y)
    (hm : ∀ A ∈ zones K D, l A ∈ Z)
    (hc : ∀ A ∈ zones K D, ∀ B ∈ zones K D, (groups K).hit A B ↔ J.hit (l A) (l B)) :
    total f D = gas G w D • gas J
      (packUp K D l (Polymer.dressed G D w (Polymer.renew G f u))) Z := by
  rw [h.remove he hp hn,(((h.renew u).dressed w).coarsen hk).assemble hm hc]

end Polymer
end Plaquette
