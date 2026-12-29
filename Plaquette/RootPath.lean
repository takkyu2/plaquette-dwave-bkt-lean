module

public import Plaquette.RootPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Fix one convergent sequence of auxiliary fields for the prescribed canonical sequence. -/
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

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {j : ℕ → ℕ}

include h in
theorem path (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ)) (hl : 0.56 ≤ ρ) (hu : ρ ≤ 0.94) :
    ∃ s ∈ fieldBand, ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 s) ∧
      ∀ᶠ n in atTop, Range n r m (j n) ∧ a n ∈ fieldBand ∧
        Bridge (vary P σ (a n)) n r m q (j n) := by
  classical
  let Good (n : ℕ) (x : ℝ) := Pick P σ n r m q (j n) x ∧
    IsMinOn (values P σ n r m q (j n)) fieldBand x
  have he : ∀ᶠ n in atTop, ∃ s, Good n s := by
    filter_upwards [large (expense P r m q) r m,between hd hl hu] with n hn hk
    exact exists_pick_on h hg ht hn hk (Tide.continuous P σ n r m q)
  let a (n : ℕ) := if hv : ∃ x, Good n x then hv.choose else 0
  have ha : ∀ᶠ n in atTop, Good n (a n) := by
    filter_upwards [he] with n hn
    unfold a
    rw [dite_eq_left hn]
    exact hn.choose_spec
  have hw : ∀ᶠ n in atTop, a n ∈ fieldBand := ha.mono fun _ hn => abs_le.mp hn.1.1
  obtain ⟨s,hs,hv⟩ := unique_field h hd hw (ha.mono (fun _ hi => hi.2))
  refine ⟨s,hs,a,hv,?_⟩
  filter_upwards [every h,ha,hw,between hd hl hu] with n hn hh hw hk
  exact ⟨hk,hw,hn _ hh.1.1 _ hk.ok hh.1⟩

end Tide
end Track
end Plaquette
