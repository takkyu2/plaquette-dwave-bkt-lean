module

public import Plaquette.LoamStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A volume-independent unit bound on a single input, scalar and shifted allocation. -/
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


def Quiet (j k : ℕ) (w : Label n → ℂ) :=
  Sparse (edgeGas j k (id : Label n → Label n)) (fun X => ‖w X‖) (labels n j)

structure Budget (s h : ℝ) (j k : ℕ) (p : Plan n) : Prop where
  inverses : GoodGas j k p
  quiet : Quiet j k (p.cash j)
  before : ∀ X ∈ labels n j, Test.Bound s (h/2) j X (p.source X) 1
  after : ∀ X ∈ labels n j, ∀ o, Test.Bound s (h/2) k {o} (funded j p.give X o) 1

theorem quiet_of {q : Label n → ℝ} {w : Label n → ℂ}
    (hs : Sparse (edgeGas j k (id : Label n → Label n)) q (labels n j))
    (hm : ∀ X ∈ labels n j, ‖w X‖ ≤ q X) : Quiet j k w := by
  refine ⟨fun _ _ => norm_nonneg _,fun X hx => ?_⟩
  exact le_trans (sum_le_sum fun _ hy => hm _ (mem_hood.mp hy).1) (hs.small X hx)

theorem room_ok {p : Plan n} {q : Label n → ℝ} {f : Label n → Site n → ℝ}
    (hg : Grant s (h/2) j k p q f)
    (hr : Room j k b r M (slots n j) home (sumSlot j q f) (basal (p.cash j)))
    (he : enough b r 1 M) (hq : Quiet j k (p.cash j)) :
    Budget s h j k p := by
  have hb := hr.pay le_rfl he
  have unit (a : Slot n) (ha : a ∈ slots n j) : sumSlot j q f a ≤ 1 :=
    (le_mul_of_one_le_left (hb.nonneg _ ha) (hb.one _ ha)).trans
      ((hb.up a ha).trans ((hb.sparse.point ha).trans (by norm_num)))
  refine ⟨weaker (stable hb.sparse (fun x hx => (le_mul_of_one_le_left
    (norm_nonneg _) (hb.one x hx)).trans (hb.const x hx))) hr.active,hq,?_,?_⟩
  · exact fun X hx => (hg.source X hx).cost.mono (unit (X,none) (mem_slots.mpr hx))
  intro X hx o
  by_cases hv : valid j X o
  · rw [funded,ite_eq_left hv]
    have ht := unit (X,some o) (mem_slots.mpr hx)
    simp only [sumSlot,retain,funded,hv,ite_true] at ht
    exact (hg.root X hx o hv).cost.mono ht
  rw [funded,ite_eq_right hv]
  exact (Test.Bound.zero ..).mono zero_le_one

theorem budget {ρ : ℝ} (c : Setup n s h j k b r ρ)
    (g : v.Live s h j r M) (a : D.CanLift s h j) (u : Sized s (h/2) j r G N)
    (he : enough b r 1 (sourceBudget h (globalFee M v.t) N)) :
    Budget s h j k (D.tilted s h j k v G) ∧
    Quiet j k ((Background.reference j k v).cash j) := by
  obtain ⟨q,hq⟩ := g.good
  obtain ⟨w,hw⟩ := u
  have hv := c.tilted_grant hq g.ready a hw
  have hl := (c.tilted_payment hq g.ready hw).double
  have hh := ((c.reference_fee hq g.ready).reduce c.one).add (hw.reduce c.one)
  have hz := hh.sparse c.wide.toZoom (fun _ hx => (mem_labels.mp hx).1)
    (he.sum c.one c.wide.pos.le hh.base)
  refine ⟨room_ok hv (hv.room c.wide c.heavy hl) he
    (quiet_of hz fun _ hx => c.tilted_fee hq g.ready hw D hx),quiet_of hz ?_⟩
  intro X hX
  have hh₁ := ((c.reference_fee hq g.ready).good X hX).heat c.wide.scale_lt.le
  refine le_trans (b:=totalFee j v.t q X) ?_
    (le_add_of_nonneg_right (hw.good X hX).cost.nonneg)
  rw [Plan.cash]
  split
  · exact hh₁.cost.fixed_value c.pos.le
  rw [norm_zero]
  exact hh₁.cost.nonneg

end Loam
end Coarse
end Plaquette
