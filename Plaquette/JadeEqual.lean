module

public import Plaquette.JadeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The diagonal of the auxiliary matrix is the disconnected local scale. The off-diagonal values are the measured pairs. -/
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
include hP

theorem plain_limit (x : Site n) :
    Tendsto (fun N => rescale hr P n m q * portion (activity hr hm F P) N x x)
      atTop (𝓝 (scaleD P)) := by
  let G := hub P r m q
  have hh := Harmonic.total G none P.β (Odd.grand n r m) (1 : RealOp (Orb r m) n none)
  rw [mul_one] at hh
  have ht : HasSum (loops G none P.β) (Z none (H G n) P.β) := hh
  have hu := (ht.mul_left (scaleD P)).div_const (Z none (H G n) P.β)
  rw [mul_div_cancel_right₀ _ (Z_pos G (Odd.grand n r m) P.β).ne'] at hu
  apply portion_limit hu
  · intro j hj f
    have hj' : loops G none P.β j ≠ 0 := fun he => hj (by simp [he])
    rw [source_free G none P.β (Odd.grand n r m) hj' f,sub_self,mul_zero]
  intro j hj
  have hc : closed j := fun f => by simpa using hj f
  have hd : Source 0 0 j := by rw [Source,Height.closed_net hc];simp [Height.source]
  rw [show loops G none P.β j = _ from target_loop hr hm hP F hd,rescale,div_mul_eq_mul_div,
    mul_assoc]

omit hP in
theorem squeeze {u v w t : ℕ → ℝ} {a b c d : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hw : Tendsto w atTop (𝓝 c)) (ht : Tendsto t atTop (𝓝 d))
    (h : ∀ᶠ N in atTop, u N ≤ t N ∧ 2 * v N + 2 * w N - 3 * t N ≤ u N) :
    a ≤ d ∧ 2*b+2*c-3*d ≤ a := by
  exact ⟨le_of_tendsto_of_tendsto hu ht (h.mono fun _ he => he.1),
    le_of_tendsto_of_tendsto (((hv.const_mul 2).add (hw.const_mul 2)).sub (ht.const_mul 3))
      hu (h.mono fun _ he => he.2)⟩

end Track
end Plaquette
