module

public import Plaquette.MolElbowProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Continuity of each fixed-size pressure derivative, using only projected traces. -/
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

namespace Tide
open Angular Plaquette.Mol.Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

def fieldInk (hr : 2 ≤ r) (P : Tuning) (σ : ℝ) (f g : ℕ → Copy m)
    (n : ℕ) (x : ℝ) :=
  ink hr n (vary P σ x) f g

theorem ink_near (hf : Fresh f P.p) (hg : Fresh g P.p) (hx : Good P c σ a s) (n : ℕ) :
    Ready a (capacity c) (fieldInk h.length P σ f g n s) :=
  (Rain.shifted h hx.1).ink_ready hf hg hx.2

variable (hf : Fresh f P.p) (hg : Fresh g P.p) (hl : Usable l) (hx : Good P c σ a s)
  (hu : Tendsto θ atTop (𝓝 s)) (hv : ∀ᶠ i in atTop, Good P c σ a (θ i))
  (hn : Large (expense P r m c) n r m) (hy : 2*l.length ≤ Plaquette.side n)

include hf hg hl hx hu hv hn hy in
theorem read_pair_follows (p : Elbow.Mark n) :
    let F := fieldInk h.length P σ f g n
    let Y := fun x => Elbow.offset (F x {first l p}) (jump l p) 0 / Elbow.loop (F x ∅) 0
    Tendsto (fun i => Y (θ i)) atTop (𝓝 (Y s)) := by
  intro F Y
  obtain ⟨w,hw,_⟩ := small_jump l p hy
  have ht := Rain.shifted h hx.1
  have hh := readPair_cont P σ c f g l p w (scaleD_pos ht.ok).ne'
    (valid_zero ht (hn.shift σ s)).ne'
  have he : Y s = readPair (r:=r) (vary P σ s) c f g l p w := pair_read ht hf hg hl hy p hw
  rw [he]
  refine (hh.tendsto.comp hu).congr' ?_
  filter_upwards [hv] with i hi
  exact (pair_read (Rain.shifted h hi.1) hf hg hl hy p hw).symm

include hf hg hl hx hu hv hn hy in
theorem ink_follows (ha : Big a) (hb : 2*a ≤ capacity c) :
    let F := fieldInk h.length P σ f g n
    Tendsto (fun i => Elbow.signal a l (F (θ i))) atTop (𝓝 (Elbow.signal a l (F s))) := by
  intro F
  have he (x : ℝ) (he : Good P c σ a x) :
      Elbow.signal a l (F x) = (∑ p : Elbow.Mark n, Elbow.offset (F x {first l p}) (jump l p) 0 /
        Elbow.loop (F x ∅) 0) / (Plaquette.side n:ℝ)^2 := by
    rw [Elbow.signal_eq (ink_near h hf hg he n) ha hb (summable_ink h.length _ f g)]
    rw [moment,Finset.sum_div]
  rw [he s hx]
  refine Tendsto.congr' ?_ ((tendsto_finsetSum univ (fun p _ =>
    read_pair_follows h hf hg hl hx hu hv hn hy p)).div_const _)
  filter_upwards [hv] with i hi
  exact (he _ hi).symm

end Tide
end Track
end Mol
end Plaquette
