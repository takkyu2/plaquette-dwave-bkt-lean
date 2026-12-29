module

public import Plaquette.ElbowScope
public import Plaquette.RootVariable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recover each marked coefficient from a projected trace with two specified labels. -/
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

namespace Tide
open Angular Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

def readPair (P : Tuning) (q : ℕ) (f g : ℕ → Copy m) (l : Form) (p : Elbow.Mark n)
    (w : Winding) :=
  Rain.cut P q (block none (observable (leftLabel p (corner r (f 0)) (corner r (g 0)))
    (rightLabel p (corner r (f 0)) (corner r (g 0))) (Elbow.start l p) (Elbow.stop l p))) (twice w) /
    (scaleD P * zero P n r m q)

theorem pair_read (hf : Fresh f P.p) (hg : Fresh g P.p) (hl : Usable l)
    (hn : 2*l.length ≤ Plaquette.side n) (p : Elbow.Mark n) {w : Winding}
    (hw : dir (jump l p) = twice w) :
    let A := ink h.length B.population n P f g
    Elbow.offset (A {first l p}) (jump l p) 0 / Elbow.loop (A ∅) 0 =
      readPair (r:=r) P q f g l p w := by
  intro A
  have hb := Rain.reserve h
  have hr : Ready (Track.width P c) (capacity c) A :=
    h.ink_ready hf hg (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))
  have hc := hr.cost_all h.rate hb
  let u := leftLabel p (corner r (f 0)) (corner r (g 0))
  let v := rightLabel p (corner r (f 0)) (corner r (g 0))
  have hd : Odd.Draw (Track.width P c) (scaleD P * common h.length P n m q)
      (Elbow.start l p) (Elbow.stop l p) (Cable.coat (Track.width P c) (A {first l p}))
      (pairWeight (hub P r m q) none P.β u v (Elbow.start l p) (Elbow.stop l p)) :=
    Cable.draws _ _ (h.ink_correct hl hn p)
  have he := hd.cut h.rate (hc _).2.1 (fun _ hh => Height.charged_net
    (source_pair (hub P r m q) none P.β (Odd.grand n r m) u v _ _ hh)) w
  have hz : A ∅ = activity h.length B.population (n:=n) (fun _ => g) P := by
    have hp : tape (n:=n) r f g ∅ = fun _ => g := by funext x; simp [tape]
    unfold A ink
    rw [hp]
  have h₀ : twice 0 = 0 := by ext;simp [twice]
  have hh : twice 0 + dir (jump l p) = twice w := by rwa [h₀,zero_add]
  have ht := Elbow.offset_at h.rate (hc {first l p}) (travel l p) hh
  rw [h₀] at ht
  rw [ht,Elbow.at_zero h.rate (hc ∅),hz,readPair,Rain.cut,he,zero_bulk h n hg]
  rw [← mul_assoc (scaleD P) (common ..),
    mul_div_mul_left _ _ (mul_pos (scaleD_pos h.ok) (common_pos h.length h.ok n)).ne']

theorem readPair_cont (P : Tuning) (σ : ℝ) (q : ℕ) (f g : ℕ → Copy m)
    (l : Form) (p : Elbow.Mark n)
    (w : Winding) (hs : scaleD (vary P σ s) ≠ 0)
    (hp : zero (vary P σ s) n r m q ≠ 0) :
    ContinuousAt (fun u => readPair (r:=r) (vary P σ u) q f g l p w) s := by
  let X : Matter n r m := observable
    (leftLabel p (corner r (f 0)) (corner r (g 0)))
    (rightLabel p (corner r (f 0)) (corner r (g 0))) (Elbow.start l p) (Elbow.stop l p)
  have h₁ := (analytic (vary P σ 0) q X true (twice w)).continuous
  have h₂ : Continuous (fun u : ℝ =>
      (series (vary P σ 0) q X true (twice w) ↑(slope P*(u-0))).re) :=
    Complex.continuous_re.comp (h₁.comp (by fun_prop))
  simp only [real,Complex.ofReal_re] at h₂
  have h₃ : Continuous (fun u => scaleD (vary P σ u)) := by
    simp only [scaleD,ampD,vary]
    fun_prop
  exact h₂.continuousAt.div (h₃.mul (Tide.continuous P σ n r m q)).continuousAt (mul_ne_zero hs hp)

end Tide
end Track
end Plaquette
