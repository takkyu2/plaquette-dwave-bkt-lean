module

public import Plaquette.MolRiverBoth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum the electronic winding comparison before passing to either observable. -/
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

open Plaquette.Mol.Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open River
variable (hk : Range n r m k) (hb : Bridge P n r m c k)
  {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m c) a₁)

include h hk ha in
theorem lower :
    0 < emptyW G (some k) P.β n 0 ∧ emptyW G (some k) P.β n 0 ≤ grant (expense P r m c) := by
  have hv := Bank.charge_ok hk.ok
  refine ⟨center_pos _ _ _ hv h.e.le,(le_abs_self _).trans
    ((empty_tail G _ _ hv h.e.le 0).trans ?_)⟩
  simp [crude ha,Harmonic.size]

include h hk hb ha
theorem denom :
    |1/emptyW G (some k) P.β n 0 - 1/emptyW (hub P r m c) none P.β n 0| ≤
      River.error (expense P r m c) n :=
  (closed h hk hb ha).sum (closed_sum _ _ _ (Bank.charge_ok hk.ok))
    (closed_sum _ _ _ (Seam.grand n r m))

theorem twist (i : Bool) (hi : |P.β*stiffness (hub P r m c) n none P.β i| ≤ T) :
    |P.β*stiffness G n (some k) P.β i - P.β*stiffness (hub P r m c) n none P.β i| ≤
      River.allowance (expense P r m c) T n := by
  have hv := lower h hk ha
  have ht := (closed h hk hb ha).weight (response_sum _ _ _ (Bank.charge_ok hk.ok) h.e i)
    (response_sum _ _ _ (Seam.grand n r m) h.e i)
  simpa only [one_mul] using River.split hv.1 hv.2 ht (denom h hk hb ha)
    zero_le_one (scale_one _) (M:=T) (by rw [one_mul];exact hi)

theorem correlation (i j : Copy m) (hxy : Sample (observable (corner r i) (corner r j) x y))
    (hK : 134400000 ≤ K)
    (hi : |Horizon.gain K x y * corr (hub P r m c) none P.β (corner r i) (corner r j) x y| ≤ T) :
    |Horizon.gain K x y * corr G (some k) P.β (corner r i) (corner r j) x y -
      Horizon.gain K x y * corr (hub P r m c) none P.β (corner r i) (corner r j) x y| ≤
      River.allowance (expense P r m c) T n := by
  have hv := lower h hk ha
  have ht := (paired_obs h hk hb ha i j hxy).sum
    (charge_sum _ _ _ (Bank.charge_ok hk.ok) _ _ _ _) (charge_sum _ _ _ (Seam.grand n r m) _ _ _ _)
  exact River.split hv.1 hv.2 ht (denom h hk hb ha)
    (Horizon.gain_pos K x y).le (gain_bound hK x y) hi

end Tide

end Track
end Mol
end Plaquette
