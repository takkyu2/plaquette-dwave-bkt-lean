module

public import Plaquette.MolElbowGrand
public import Plaquette.ElbowSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Spatial thermodynamic limit for the unshifted tuning, including the endpoints. -/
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

include h in
theorem Window.local_limit :
    ∃ W, SpinWave.Local (Result.values (hub P r m c) (corner r) (fun _ => none) P.β) id W := by
  apply Result.full_local
  intro x y hxy i j
  obtain ⟨l,p,hl,hp⟩ := choose_arms hxy
  obtain ⟨f,h₁,hf⟩ := Crown.reserve (J:=Plaquette.Track.Label m) i (enough_labels h.ok)
  obtain ⟨g,h₂,hg⟩ := Crown.reserve (J:=Plaquette.Track.Label m) j (enough_labels h.ok)
  let A := fun n => ink h.length n P f g
  have hb := Rain.reserve h
  have hr (n : ℕ) : Ready (width P c) (capacity c) (A n) :=
    h.ink_ready hf hg (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))
  have hu := Elbow.uniform (H:=fun n (_ : Unit) => A n) (I:=fun _ => True)
    h.rate hb (fun _ _ _ _ => ink_patch h.length) (Eventually.of_forall fun n _ _ => hr n) l
  obtain ⟨z,hz⟩ := hu.exists_limit (s:=()) trivial
  have he : Tendsto (Horizon.leak (expense P r m c)) atTop (𝓝 0) := by
    simpa using Horizon.goes_away (expense P r m c) 0
  have hv : Resolved (width P c) (capacity c) l A
      (fun _ => hub P r m c) P.β (corner r (f 0)) (corner r (g 0)) (fun _ => scaleD P)
      (Horizon.leak (expense P r m c)) (expense P r m c) := by
    filter_upwards [eventually_ge_atTop (2*l.length)] with n hn
    have hx : 2*l.length ≤ side n := by unfold side;omega
    exact ⟨hr n,summable_ink h.length _ f g,rfl,⟨_,h.ink_correct hl hx⟩,⟨_,h.ink_scope hf hg hl hx⟩⟩
  refine ⟨scaleD P*z/16,?_⟩
  have hh := hv.follows h.rate hb h.e.le he (hz.const_mul (scaleD P)) p
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Elbow.value,Result.samples]
  rw [h₁,h₂,(hp n).1,(hp n).2]

end Track
end Mol
end Plaquette
