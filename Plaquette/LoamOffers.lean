module

public import Plaquette.LoamField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Translation costs for the allocations and the scalar terms in a common patch. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}

variable {E : Background n} {F : Batch n}
    (a : D.CanLift s h j) (a' : E.CanLift s h j)
    (c : Budget s h j k (D.tilted s h j k v G))
    (c' : Budget s h j k (E.tilted s h j k v F))
    (p : Patch s h t ε j k D E o d)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (hh : 0 ≤ h)
    (hj : j ≤ k) (hm : 1 ≤ M)


include c c' p he hu hh a a' in
theorem offers (hx : X ∈ labels n j) (hs : X ⊆ square o d) (x : Site n) :
    Link s (h/4) t ε k {x} (funded j (D.tilted s h j k v G).give X x)
      (funded j (E.tilted s h j k v F).give X x) 1 := by
  obtain ⟨ψ,hψ,hl⟩ := p.relative
  refine moved hψ he hu hh (c.after X hx x) (c'.after X hx x) ?_
  by_cases hr : D.remote j X
  · have h' := (p.same X hs).mp hr
    by_cases hv : valid j X x
    · have hf := (a'.gives hx hv.1 h').1
      have hd := lifted_add (within hl hs) hf
      rw [Background.tilted_give a hx hr hd,Background.tilted_give a' hx h' hf,translated]
    simp [funded,hv]
  have hr' := mt (p.same X hs).mpr hr
  simp [funded,Background.tilted,hr,hr']

include c p he hh hj hm in
theorem coins (hx : X ∈ labels n j) (hs : X ⊆ square o d)
    (hg : Link s (h/4) t ε j X (G X) (F X) M) :
    Dual ε ((D.tilted s h j k v G).cash j X) ((E.tilted s h j k v F).cash j X) M := by
  by_cases hr : D.remote j X
  · have hr' := (p.same X hs).mp hr
    have hv := c.quiet
    unfold Quiet at hv
    have ht := hv.point hx
    rw [Background.tilted_cash _ _ _ _ _ hr] at ht
    rw [Background.tilted_cash _ _ _ _ _ hr,Background.tilted_cash _ _ _ _ _ hr']
    exact .same he (ht.trans (by linarith))
  have hr' := mt (p.same X hs).mpr hr
  simp only [Plan.cash,Background.tilted,ite_eq_right hr,ite_eq_right hr']
  split
  · exact (hg.heat hj).extract (by positivity)
  exact Dual.zero he (by linarith)

end Loam
end Coarse
end Plaquette
