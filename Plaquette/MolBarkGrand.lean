module

public import Plaquette.MolBarkSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The grand-canonical helicity modulus has a thermodynamic limit without passing to subsequences. -/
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
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

include h in
theorem Window.stiffness_limit :
    Stem.Limit (fun n => stiffness (hub P r m c) n none P.β false) := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  let A (n : ℕ) := activity (n:=n) h.length (fun _ => f) P
  let S (n D : ℕ) := Stem.signal (width P c) D (A n)
  have hb := h.spare
  have ha (n : ℕ) : Stem.Ready (width P c) (capacity c) (A n) :=
    h.path_ready f hf
  have hs : ∀ D, Stem.Limit (fun n => S n D) :=
    Stem.converges (H:=A) h.rate hb (fun _ _ => Graft.molecule h.length P f)
      (Eventually.of_forall ha)
  refine Stem.limit (S:=S) h.cell_count h.e hs ?_
  intro t ht hu
  obtain ⟨E,he,he',hw⟩ := tuning h.rate
  filter_upwards [Stem.few,hw,Horizon.prepare (expense P r m c) (bound c)
    (scaleD_pos h.ok) he he' ht] with n hn hh hv
  obtain ⟨A,L,z,hz,hd⟩ := h.sampled f hf h.rate hb (ha n) hn (he' n) hh
  obtain ⟨hl,hr,hk⟩ := h.natural_range hz.2.2.1
  have hp := h.compare ht (by linarith) hk hv (h.together hz)
  refine ⟨_,hl,hr,hd,(hp.1 false).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith)
    (PairLimit.variance_pos (h.cell_count.trans_le hl)).le

end Track
end Mol
end Plaquette
