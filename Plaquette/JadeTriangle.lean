module

public import Plaquette.JadeEqual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exact three-site estimate for arbitrary physical labels, at every volume in the low-temperature window. -/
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

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

namespace Window
include h
variable {z' : Site n}

theorem chosen (fresh : ∀ v, Fresh (F v) P.p) (hxy : x ≠ y) (hx : x ≠ z') (hy : y ≠ z') :
    selected F P q x y ≤ scaleD P ∧
    2 * selected F P q x z' + 2 * selected F P q y z' - 3 * scaleD P ≤ selected F P q x y := by
  refine Track.squeeze (marked_limit h.length B.population h.ok F hxy)
    (marked_limit h.length B.population h.ok F hx) (marked_limit h.length B.population h.ok F hy)
    (plain_limit h.length B.population h.ok F x) ?_
  filter_upwards [h.angular F fresh] with N hN
  obtain ⟨ht,hu⟩ := Angular.finite_sums hN x y z'
  have hp := (prob_pos h.length h.ok n).le
  refine ⟨mul_le_mul_of_nonneg_left ht hp,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hu hp]

theorem triangle (hxy : x ≠ y) (hx : x ≠ z') (hy : y ≠ z') (i j k : Copy m) :
    let D := fun (u v : Site n) s t => corr (hub P r m q) none P.β (corner r s) (corner r t) u v
    D x y i j ≤ scaleD P ∧
    2 * D x z' i k + 2 * D y z' j k - 3 * scaleD P ≤ D x y i j := by
  intro D
  let choices (v : Point n r) : Copy m := if v.1=x then i else if v.1=y then j else k
  choose F hF hf using fun v => Crown.reserve (J:=Label m) (choices v) (enough_labels h.ok)
  simpa only [D,selected,hF,choices,joint,↓reduceIte,ite_eq_right hxy.symm,ite_eq_right hx.symm,ite_eq_right hy.symm]
    using h.chosen F hf hxy hx hy

end Window

end Track
end Plaquette
