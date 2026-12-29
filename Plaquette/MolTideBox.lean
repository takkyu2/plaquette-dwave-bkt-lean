module

public import Plaquette.MolJadeEqual
public import Plaquette.TideFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extensive pressure bounds after exact projection and removal of all Fourier cutoffs. -/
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

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

namespace Tide
open Angular

def weight (P : Tuning) (n r m : ℕ) (c : ℝ) := Z none (H (hub P r m c) n) P.β

theorem pos (P : Tuning) (n r m : ℕ) (c : ℝ) : 0 < weight P n r m c :=
  Z_pos _ (Seam.grand n r m) _

include h
theorem plain (F : Point n r → ℕ → Copy m) :
    Tendsto (fun N => common h.length P n m *
      portion (activity h.length F P) N 0 0) atTop (𝓝 (weight P n r m c)) := by
  let G := hub P r m c
  have hh := Harmonic.total G none P.β (Seam.grand n r m) (1 : RealOp (Molecule.Orb r m) n none)
  rw [mul_one] at hh
  have ht : HasSum (loops G none P.β) (weight P n r m c) := hh
  apply portion_limit ht
  · intro j hj f
    rw [source_free G none P.β (Seam.grand n r m) hj f,sub_self,mul_zero]
  intro j hj
  have hc : closed j := fun f => by simpa using hj f
  have hd : Source 0 0 j := by rw [Source,Height.closed_net hc];simp [Height.source]
  exact target_loop h.length h.ok F h.cheap.fixed hd

theorem extensive (n : ℕ) :
    |Real.log (weight P n r m c) - Real.log (common h.length P n m)| ≤ Angular.cost (capacity c) n := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  let A : Point n r → ℕ → Copy m := fun _ => f
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting
  have ht := Angular.tide ha hb (activity_inputs h.length P _ _ _)
    (Cable.coat_budget ha hb hc (h.active A (fun _ => hf))) (time_even h.length A) 0
  have hp := common_pos h.length h.ok n
  have hx := plain h A
  rw [abs_le,← Real.exp_le_exp (x:= -Angular.cost _ _),← Real.exp_le_exp (x:=Real.log _ - _),
    Real.exp_sub,Real.exp_log (pos ..),Real.exp_log hp,le_div_iff₀ hp,div_le_iff₀ hp,
    mul_comm _ (common ..),mul_comm _ (common ..)]
  exact ⟨ge_of_tendsto hx (ht.mono fun _ he => mul_le_mul_of_nonneg_left he.1 hp.le),
    le_of_tendsto hx (ht.mono fun _ he => mul_le_mul_of_nonneg_left he.2 hp.le)⟩

end Tide

end Track
end Mol
end Plaquette
