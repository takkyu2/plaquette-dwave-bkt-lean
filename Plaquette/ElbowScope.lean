module

public import Plaquette.ElbowExact
public import Plaquette.RainZone
public import Plaquette.PanAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The exact winding estimates hold simultaneously for every mark of a fixed shape. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q d c : ℕ} {P : Tuning} {B : Provision c r m q}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Window
include h

theorem ink_scope (hf : Fresh f P.p) (hg : Fresh g P.p)
    (hl : Usable l) (hn : 2*l.length ≤ side n) :
    Readout l (ink h.length B.population n P f g)
      (closedRatio (hub P r m q) none P.β n)
      (observe l (hub P r m q) P.β (corner r (f 0)) (corner r (g 0)))
      (scaleD P) (Odd.scale (hub P r m q) n P.β (common h.length P n m q))
      (Horizon.leak (expense P r m q) n) := by
  let A := ink h.length B.population n P f g
  have hb := Rain.reserve h
  have hr : Ready (width P c) (capacity c) A :=
    h.ink_ready hf hg (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))
  have hc := hr.cost_all h.rate hb
  have hw : |scaleD P| ≤ 1 := by
    rw [abs_of_pos (scaleD_pos h.ok)]
    linarith [h.max_weight]
  refine Elbow.readout h.rate hc hn hw h.e.le ?_ ?_ ?_
  · intro w
    let L := common h.length P n m q
    have hd : Odd.Draw (width P c) (1*L) 0 0 (Cable.coat (width P c) (A ∅))
        (loops (hub P r m q) none P.β) := by
      rw [one_mul]
      exact Cable.draws _ _ (fun _ ht => target_loop h.length B.population h.ok
        (tape r f g ∅) ht)
    have he := Odd.Draw.bound h.ok.matchL h.lamp h.ok.setting.inside h.ok.positive
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper h.rate (hc ∅).2.1 Odd.test_id w hd
      (Odd.unit_source (hub P r m q) n P.β)
    rw [one_mul] at he
    exact he.trans (small_charge _ _).1
  · intro p w
    let u := leftLabel p (corner r (f 0)) (corner r (g 0))
    let v := rightLabel p (corner r (f 0)) (corner r (g 0))
    have hd : Odd.Draw (width P c) (scaleD P * common h.length P n m q)
        (Elbow.start l p) (Elbow.stop l p) (Cable.coat (width P c) (A {first l p}))
        (pairWeight (hub P r m q) none P.β u v (Elbow.start l p) (Elbow.stop l p)) :=
      Cable.draws _ _ (h.ink_correct hl hn p)
    exact (Odd.Draw.bound h.ok.matchL h.lamp h.ok.setting.inside h.ok.positive
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper h.rate (hc _).2.1
      (Odd.test_pair u v (Elbow.start l p) (Elbow.stop l p)) w hd
      (fun _ he => Height.charged_net (source_pair (hub P r m q) none P.β
        (Odd.grand n r m) _ _ _ _ he))).trans (small_charge _ _).1
  intro i w hi
  obtain ⟨h₁,h₂⟩ := Odd.both_odd h.ok.matchL h.lamp h.ok.setting.inside h.ok.positive
    (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper Veil.cap_pos Veil.cap_lt.le n i w hi
  exact ⟨h₁.trans (small_charge _ _).2,fun u v x y =>
    (h₂ u v x y).trans (small_charge _ _).2⟩

end Window

end Track
end Plaquette
