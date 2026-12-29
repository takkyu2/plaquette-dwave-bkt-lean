module

public import Plaquette.JadeTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Remove the finite Fourier cutoff at fixed volume. One common multiplier recovers all off-diagonal pairs. -/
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

open Angular
open scoped Classical

theorem portion_limit {b t : ℝ} {T : Current n → ℝ} (ht : HasSum T t)
    (h₁ : ∀ j, T j ≠ 0 → openPair x y j)
    (h₂ : ∀ j, openPair x y j → T j = b * A₀ univ j) :
    Tendsto (fun N => b * portion A₀ N x y) atTop (𝓝 t) := by
  have hh : HasSum (fun j => b * (if openPair x y j then A₀ univ j else 0)) t := by
    refine ht.congr_fun fun j => ?_
    by_cases hj : openPair x y j
    · simp [hj,h₂ j hj]
    have he := not_ne_iff.mp (mt (h₁ j) hj)
    simp [hj,he]
  simpa only [portion,mul_sum,Function.comp_def] using hh.comp (reach n)

def rescale (P : Tuning) (n m q : ℕ) :=
  scaleD P * common hr P n m q / Z none (H (hub P r m q) n) P.β
def selected (P : Tuning) (q : ℕ) (x y : Site n) :=
  corr (hub P r m q) none P.β (corner r (F (joint r x) 0)) (corner r (F (joint r y) 0)) x y

include hP
theorem prob_pos (n : ℕ) : 0 < rescale hr P n m q :=
  div_pos (mul_pos (scaleD_pos hP) (common_pos hr hP n))
    (Z_pos _ (Odd.grand n r m) _)

theorem marked_limit (hne : x ≠ y) :
    Tendsto (fun N => rescale hr P n m q * portion (activity hr hm F P) N x y)
      atTop (𝓝 (selected F P q x y)) := by
  let G := hub P r m q
  let p := corner r (F (joint r x) 0)
  let u := corner r (F (joint r y) 0)
  have ht : HasSum (fun j => pairWeight G none P.β p u x y j / Z none (H G n) P.β)
      (selected F P q x y) :=
    (Harmonic.total G none P.β (Odd.grand n r m) (block none (observable p u x y))).div_const _
  refine portion_limit ht (fun j hj => source_pair G none P.β (Odd.grand n r m) p u x y
    (fun he => hj (by simp [he]))) ?_
  intro j hj
  rw [rescale,div_mul_eq_mul_div]
  exact congrArg (· / _) (target_pair hr hm hP F hne (Height.charged_net hj))

end Track
end Plaquette
