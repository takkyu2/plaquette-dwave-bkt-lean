module

public import Plaquette.LoamSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A fixed patch of inputs controls a fixed patch of the next activity. -/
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


def nextPrice (d : ℕ) (M : ℝ) := (count d:ℝ)*M + 2^count d * highPrice (count d) M

def GoodGas (j k : ℕ) (z : Plan n) :=
  Stable (mid k (home (n:=n))) (basal (z.cash j)) (slots n j)

structure Wrapped (s h t ε : ℝ) (j k : ℕ) (z z' : Plan n)
    (o : Site n) (d : ℕ) (M : ℝ) : Prop where
  input : ∀ a ∈ relevant j o d, Link s h t ε j (place j a)
    (basal z.source a) (basal z'.source a) M
  output : ∀ a ∈ relevant j o d, Link s h t ε k (place j a)
    (z.output j k a) (z'.output j k a) M
  coins : ∀ a ∈ relevant j o d, Dual ε (basal (z.cash j) a) (basal (z'.cash j) a) M

theorem compare_step {z z' : Plan n} (hu : GoodGas j k z) (hw : GoodGas j k z')
    (he : 0 ≤ ε) (hm : 1 ≤ M) (hj : j ≤ k)
    (hc : Wrapped s h t ε j k z z' o (d+spanR j) M) (hr : X ⊆ square o d) :
    Link s h t ε k X (z.next j k X) (z'.next j k X) (nextPrice (d+spanR j) M) := by
  have hk := count_le j o (d+spanR j)
  have hl : relevant j o (d+spanR j) ⊆ slots n j := filter_subset ..
  have hh := tail_link hu hw he hm hj hl hk (fun a ha => (place_move a (hl ha)).sub)
    hc.input hc.output hc.coins (empty_cut hr z j k) (empty_cut hr z' j k)
  rw [Background.normal_form,Background.normal_form,Pi.add_apply,Pi.add_apply]
  refine Link.add ?_ hh
  unfold press
  refine Link.trim he (zero_le_one.trans hm) hk _ ?_ ?_ ?_
  · intro a ha hn
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    exact (absent ha hr hx.subset hn z k).2.1
  · intro a ha hn
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    exact (absent ha hr hx.subset hn z' k).2.1
  intro a ha hb
  rw [← (mem_filter.mp ha).2]
  exact hc.output a hb

end Loam
end Coarse
end Plaquette
