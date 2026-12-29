module

public import Plaquette.AuroraZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Average the same-field row before comparing the two midpoint observables. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal.Light.Aurora
open Filter Topology Real
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d N : ℕ} {b g β α : ℝ}

open Matrix Tensor Plaquette.Lattice Plaquette.Lattice.Time Plaquette.Lattice.Time.Band Surface
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem row_center {H B : Sq κ} (h : H.IsSymm) (ha : 0 < α) (hs : Bᵀ = B) :
    80*N*α * Time.pair H β (β/2) B B ≤ amount H β α N B := by
  have hc := mean_le (N:=N) (fun u => center_ineq h hs β u)
  rw [amount,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hc ha.le]

variable [NeZero n]

theorem extract (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
    {H : Sq κ} {B A : Grid n d → Sq κ} {G : Table n d} {R : Readings n d (N+1)}
    (h : H.IsSymm) (ha : 0 < α) (ht : ∀ x, (A x)ᵀ = A x) (hs : ∀ x, (B x)ᵀ = B x)
    (hr : Fits β N) (hb : 100*start n d ≤ 80*N*α)
    (hm : ∀ u v, u ≠ v → ∀ w : Grid n d → ℝ,
      Time.pair H β (lag u v) (mix w B) (mix w B) = formOf (R u v) w)
    (hi : ∀ f, 80*((N:ℝ)+1)*α*formOf (full R) (lap f) ≤ (1.001/4) * (2*n*dir f f))
    (he : ∀ u x y, 80*α*|R u u x y| ≤ 0.000001)
    (hj : ∀ x y, |joint H β (β/2) B A x y - joint H β (β/2) B B x y| ≤ 1/10^10)
    (hg : ∀ x y, |G x y - joint H β 4176 B A x y| ≤ 0.00001)
    (hl : (∑ t, pay t * bill H β α A t)/(8*0.62) +
      reserve n * vol n d ≤ mass window (spectral G)) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, G x y := by
  apply recover (estimate hm hi) (debit_bound ha he) hn hu hd hb _ hj _ hg hl
  · intro t _
    rw [spectral_joint]
    exact row_center h ha (mix_tr _ hs)
  intro t ht'
  rw [spectral_joint,spectral_joint]
  exact mean_row h hr ha (mix_tr _ ht) (mix_tr _ hs) (rate_strict ht')

end Crystal.Light.Aurora
end Plaquette
