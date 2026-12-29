module

public import Plaquette.MolElbowExact
public import Plaquette.MolRainZone
public import Plaquette.MolPanLeader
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
namespace Mol
open scoped Plaquette.Seven
namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m d : ℕ} {c : ℝ} {P : Tuning} {B : Provision c r m}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Window
include h

theorem ink_scope (hf : Fresh f P.p) (hg : Fresh g P.p)
    (hl : Usable l) (hn : 2*l.length ≤ side n) :
    Readout l (ink h.length n P f g)
      (closedRatio (hub P r m c) none P.β n)
      (observe l (hub P r m c) P.β (corner r (f 0)) (corner r (g 0)))
      (scaleD P) (Seam.scale (hub P r m c) n P.β (common h.length P n m))
      (Horizon.leak (expense P r m c) n) := by
  let A := ink h.length n P f g
  have hb := Rain.reserve h
  have hr : Ready (width P c) (capacity c) A :=
    h.ink_ready hf hg (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))
  have hc := hr.cost_all h.rate hb
  have hw : |scaleD P| ≤ 1 := by
    rw [abs_of_pos (scaleD_pos h.ok)]
    linarith [h.max_weight]
  refine Elbow.readout h.rate hc hn hw h.e.le ?_ ?_ ?_
  · intro w
    let L := common h.length P n m
    have hd : Odd.Draw (width P c) (1*L) 0 0 (Cable.coat (width P c) (A ∅))
        (loops (hub P r m c) none P.β) := by
      rw [one_mul]
      exact Cable.draws _ _ (fun _ ht => target_loop h.length h.ok
        (tape r f g ∅) h.cheap.fixed ht)
    have he := Seam.draw_bound h.cheap
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper h.rate (hc ∅).2.1 Seam.test_id w hd
      (Seam.unit_source (hub P r m c) n P.β)
    rw [one_mul] at he
    exact he.trans (small_charge _ _).1
  · intro p w
    let u := leftLabel p (corner r (f 0)) (corner r (g 0))
    let v := rightLabel p (corner r (f 0)) (corner r (g 0))
    have hd : Odd.Draw (width P c) (scaleD P * common h.length P n m)
        (Elbow.start l p) (Elbow.stop l p) (Cable.coat (width P c) (A {first l p}))
        (pairWeight (hub P r m c) none P.β u v (Elbow.start l p) (Elbow.stop l p)) :=
      Cable.draws _ _ (h.ink_correct hl hn p)
    exact (Seam.draw_bound h.cheap
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper h.rate (hc _).2.1
      (Seam.test_pair u v (Elbow.start l p) (Elbow.stop l p)) w hd
      (fun _ he => Height.charged_net (source_pair (hub P r m c) none P.β
        (Seam.grand n r m) _ _ _ _ he))).trans (small_charge _ _).1
  intro i w hi
  obtain ⟨h₁,h₂⟩ := Seam.both_odd h.cheap
    (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper Veil.cap_pos Veil.cap_lt.le n i w hi
  exact ⟨h₁.trans (small_charge _ _).2,fun u v x y =>
    (h₂ u v x y).trans (small_charge _ _).2⟩

end Window

end Track
end Mol
end Plaquette
