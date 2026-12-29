module

public import Plaquette.GrandPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two algebraic bounds and positive equilibrium stiffness in the original grand canonical Gibbs measure. -/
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

def BKT (c r m q : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q)) (β g : ℝ) :=
  0 < slower r m q ∧ 0 < faster c ∧ faster c < 1/4 ∧
  (∀ (n : ℕ) (x y : Site n),
    (∀ i j, |corr G none β (corner r i) (corner r j) x y| ≤
      (1+(R (x-y):ℝ))^(-slower r m q)) ∧
    |avgCorr G (corner r) none β x y| ≤ (1+(R (x-y):ℝ))^(-slower r m q)) ∧
  (∃ A : ℝ, 0 < A ∧ ∀ D : ℕ, 13440000 ≤ D →
    ∀ᶠ n in atTop, ∀ x y : Site n, R (x-y)=D →
      (∀ i j, A*(1+(D:ℝ))^(-faster c) ≤ corr G none β (corner r i) (corner r j) x y) ∧
        A*(1+(D:ℝ))^(-faster c) ≤ avgCorr G (corner r) none β x y) ∧
  (∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, ∀ i, s*g^2 < stiffness G n none β i) ∧
  (∀ n i, |stiffness G n none β i| ≤ g^2 * curvature (fixedCost r m q 2)) ∧
  (∀ i, 0 < liminf (fun n => stiffness G n none β i) atTop)

include h in
theorem Window.phase : BKT c r m q (hub P r m q) P.β P.g := by
  obtain ⟨ha,hb⟩ := faster_range h.large
  refine ⟨slower_pos ..,ha,hb,?_,⟨pref P c r m q,h.pref_pos,?_⟩,
    ⟨floorS P c r m q / 2,half_pos (floor_pos ..),h.beta_stiffness⟩,h.upper,h.positive⟩
  · intro n x y
    exact ⟨h.all_upper x y,average_bound _ _ _ _ _ _ (h.all_upper x y)⟩
  intro D hD
  filter_upwards [h.lower D hD] with n hn
  intro x y he
  have hi := fun i j => hn x y i j he
  exact ⟨hi,average_above hi⟩

end Track
end Plaquette
