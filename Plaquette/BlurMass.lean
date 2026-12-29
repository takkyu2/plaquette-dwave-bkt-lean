module

public import Plaquette.BlurWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The electronic row inequality at a fixed finite spatial resolution. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

open Matrix Tensor Plaquette.Lattice Plaquette.Lattice.Time Plaquette.Lattice.Time.Band Surface
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {β α : ℝ}

namespace Blur
variable {k : ℕ}

theorem amount_nn [Nonempty κ] {H B : Sq κ} (h : H.IsSymm) (ha : 0 < α) (hs : Bᵀ = B)
    (β : ℝ) (N : ℕ) : 0 ≤ amount H β α N B := by
  apply div_nonneg (mul_nonneg ha.le (sum_nonneg fun u _ => ?_)) (by positivity)
  exact le_trans (mul_nonneg (by positivity) (time_lower h hs _ _)) (center_ineq h hs β u)

variable [NeZero n] [Nonempty κ]

theorem extract (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
    {H : Sq κ} {B A : Grid n d → Sq κ} {G : Table n d} {R : Readings n d (N+1)}
    (h : H.IsSymm) (ha : 0 < α) (ht : ∀ x, (A x)ᵀ = A x) (hs : ∀ x, (B x)ᵀ = B x)
    (hr : Fits β N) (hb : threshold k ≤ 80*N*α)
    (hm : ∀ u v, u ≠ v → ∀ w : Grid n d → ℝ,
      Time.pair H β (lag u v) (mix w B) (mix w B) = formOf (R u v) w)
    (hi : ∀ f, 80*((N:ℝ)+1)*α*formOf (full R) (lap f) ≤ (1.001/4) * (2*n*dir f f))
    (he : ∀ u x y, 80*α*|R u u x y| ≤ 0.000001)
    (hj : ∀ x, equal H β A x x ≤ 1)
    (hg : ∀ x y, |G x y - joint H β 4176 B A x y| ≤ 0.00001)
    (hl : (∑ t, pay t * bill H β α A t)/(8*0.62) +
      (0.831*0.62/8 + 0.00099) * vol n d ≤ mass window (spectral G)) :
    0.0009 * vol n d ≤ mass (low k) (spectral G) := by
  apply low_mode hn hu hd hb (estimate hm hi) (debit_bound ha he)
    (fun t => div_nonneg (positive_double h (by linarith only [hr.wide]) (mix_tr (field t) ht)) ha.le)
    (fun t => amount_nn h ha (mix_tr (field t) hs) β N)
    (Y:=spectral (joint H β (β/2) B A)) _ hj _ _ hg hl
  · intro t
    rw [spectral_equal,← Time.pair_zero]
    exact time_lower h (mix_tr _ ht) _ _
  · intro t _
    rw [spectral_joint,spectral_equal]
    exact mean_center h hr ha (mix_tr _ ht) (mix_tr _ hs)
  intro t ht'
  rw [spectral_joint,spectral_joint]
  exact mean_row h hr ha (mix_tr _ ht) (mix_tr _ hs) (rate_strict ht')


end Blur

end Light
end Crystal
end Plaquette
