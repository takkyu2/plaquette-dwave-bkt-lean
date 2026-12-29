module

public import Plaquette.MolJadeEqual
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The same fresh labels give a simultaneous three-point comparison. -/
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

namespace Window
include h
variable {z' : Site n}

theorem chosen (fresh : ∀ v, Fresh (F v) P.p) (hxy : x ≠ y) (hx : x ≠ z') (hy : y ≠ z') :
    selected F P c x y ≤ scaleD P ∧
    2 * selected F P c x z' + 2 * selected F P c y z' - 3 * scaleD P ≤ selected F P c x y := by
  refine Plaquette.Track.squeeze (marked_limit h.length h.ok F h.cheap.fixed hxy)
    (marked_limit h.length h.ok F h.cheap.fixed hx) (marked_limit h.length h.ok F h.cheap.fixed hy)
    (plain_limit h.length h.ok F h.cheap.fixed x) ?_
  filter_upwards [h.angular F fresh] with N hN
  obtain ⟨ht,hu⟩ := Angular.finite_sums hN x y z'
  have hp := (prob_pos (c:=c) h.length h.ok n).le
  refine ⟨mul_le_mul_of_nonneg_left ht hp,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hu hp]

theorem triangle (hxy : x ≠ y) (hx : x ≠ z') (hy : y ≠ z') (i j k : Copy m) :
    let D := fun (u v : Site n) s t => corr (hub P r m c) none P.β (corner r s) (corner r t) u v
    D x y i j ≤ scaleD P ∧
    2 * D x z' i k + 2 * D y z' j k - 3 * scaleD P ≤ D x y i j := by
  intro D
  let choices (v : Point n r) : Copy m := if v.1=x then i else if v.1=y then j else k
  choose F hF hf using fun v => Crown.reserve (J:=Label m) (choices v) (enough_labels h.ok)
  simpa only [D,selected,hF,choices,Plaquette.Track.joint,↓reduceIte,ite_eq_right hxy.symm,ite_eq_right hx.symm,ite_eq_right hy.symm]
    using h.chosen F hf hxy hx hy

end Window

end Track
end Mol
end Plaquette
