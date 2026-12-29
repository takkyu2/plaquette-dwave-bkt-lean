module

public import Plaquette.DeltaZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! All admissible integer counts in the density interval, at once. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
  (hn : Large (expense P r m q) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

theorem modes (n r m : ℕ) :
    (Fintype.card (Modes n r m) : ℝ) = 16*size n r m := by
  simp [Modes,Mode,Orb,Copy,size,nodes_eq,pop,Label,ZMod.card]
  ring

theorem Range.ok (hk : Range n r m k) : k ∈ Bank.counts (Modes n r m) := by
  rw [Bank.counts,mem_range,Nat.lt_succ_iff]
  have ht : (k:ℝ) ≤ Fintype.card (Modes n r m) := by
    rw [modes]
    linarith [hk.2,size_pos n r m]
  exact_mod_cast ht

include h hg ht in
theorem saddle :
    ∀ᶠ n in atTop, ∀ k, Range n r m k →
      ∃ s, |s| ≤ 0.400 ∧ Window (vary P σ s) B σ ∧ Bridge (vary P σ s) n r m q k := by
  filter_upwards [every h, large (expense P r m q) r m] with n hn hl
  intro k hk
  obtain ⟨s,hs⟩ := center h hg ht hl hk
  exact ⟨s,hs.1,Rain.shifted h (by linarith [hs.1]),hn s hs.1 k hk.ok hs⟩

end Tide

end Track
end Plaquette
