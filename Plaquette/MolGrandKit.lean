module

public import Plaquette.MolGrandWidth
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Choose the molecular population after C and N, and the electronic coupling after all three. -/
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


def toll (c : ℝ) (r : ℕ) := Cable.tolerance (capacity c) (Fin (r+1))

theorem toll_le (hc : mega^2 ≤ c) (r : ℕ) : toll c r ≤ 1 := by
  have ht : Cable.tax (Fin (r+1)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Fin (r+1)))])
      (by positivity)
  exact (mul_le_of_le_one_left (Cable.reserve_pos (capacity_big hc)).le ht).trans (min_le_left ..)

structure Provision (c : ℝ) (r m : ℕ) where
  p : ℕ
  δ : ℝ
  R₀ : ℝ
  prepared : Prepared (Label m) (Copy m) (toll c r) (maximumX c r) p δ R₀
  large : intensity c r ≤ M m

theorem provisions (hc : mega^2 ≤ c) (r : ℕ) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Provision c r m) := by
  obtain ⟨p,δ,H,hm⟩ := Wire.prepare
    (show 0 < toll c r from Cable.tolerance_pos (capacity_big hc) _) (toll_le hc r) (max_nn c r)
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (max H (intensity c r))
  filter_upwards [eventually_ge_atTop m₀] with m h₁
  have ht : max H (intensity c r) ≤ (m:ℝ) := hm₀.le.trans (by exact_mod_cast h₁)
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  have he : H ≤ pop (Label m) := by
    simp only [pop,Label,ZMod.card]
    exact ht₁.trans (by exact_mod_cast (Nat.le_succ m))
  obtain ⟨R₀,hR⟩ := hm (Label m) he (Copy m)
  exact ⟨⟨p,δ,R₀,hR,by unfold M;linarith [Nat.cast_nonneg (α:=ℝ) m]⟩⟩

def Provision.cutoff (B : Provision c r m) :=
  min (shrinkG (Label m) (Copy m) B.δ B.R₀) (Seam.threshold r m (Seam.size r m) 2 Veil.cap)

theorem Provision.positive (B : Provision c r m) : 0 < B.cutoff :=
  lt_min B.prepared.shrink_pos
    (Seam.threshold_pos _ r m (Seam.size_nn r m) (by norm_num) Veil.cap_pos Veil.cap_lt.le)

theorem Provision.unit (B : Provision c r m) : |coupling c r m| ≤ 1 := by
  rw [coupling,abs_of_nonneg (by positivity),div_le_iff₀ (Real.sqrt_pos.mpr (mult_pos _)),
    one_mul]
  exact Real.sqrt_le_sqrt B.large


end Track
end Mol
end Plaquette
