module

public import Plaquette.LightModePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Electronic zero-mode inequality with all time and space normalizations explicit. -/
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

def joint (H : Sq κ) (β t : ℝ) (B A : Grid n d → Sq κ) : Table n d :=
  fun x y => Time.pair H β t (B x) (A y)

def equal (H : Sq κ) (β : ℝ) (A : Grid n d → Sq κ) : Table n d :=
  fun x y => state H β (A x * A y)

def bill (H : Sq κ) (β α : ℝ) (A : Grid n d → Sq κ) (t : Mode n d) :=
  state H β (double H (mix (field t) A)) / α

theorem spectral_joint (H : Sq κ) (β t : ℝ) (B A : Grid n d → Sq κ) (s : Mode n d) :
    spectral (joint H β t B A) s = Time.pair H β t (mix (field s) B) (mix (field s) A) :=
  (mix_two _ _ _ _ _ _).symm

theorem spectral_equal (H : Sq κ) (β : ℝ) (A : Grid n d → Sq κ) (s : Mode n d) :
    spectral (equal H β A) s = state H β (mix (field s) A * mix (field s) A) := by
  have he := spectral_joint H β 0 A A s
  unfold joint spectral at he
  simp only [Time.pair_zero] at he
  exact he

variable [NeZero n] [Nonempty κ]

theorem extract (hn : 2 ≤ n) (hu : n ≤ 3) (hd : 10^24 ≤ d)
    {H : Sq κ} {B A : Grid n d → Sq κ} {G : Table n d} {R : Readings n d (N+1)}
    (h : H.IsSymm) (ha : 0 < α) (ht : ∀ x, (A x)ᵀ = A x) (hs : ∀ x, (B x)ᵀ = B x)
    (hr : Fits β N) (hb : floorTemp n d ≤ 80*N*α)
    (hm : ∀ u v, u ≠ v → ∀ w : Grid n d → ℝ,
      Time.pair H β (lag u v) (mix w B) (mix w B) = formOf (R u v) w)
    (hi : ∀ f, 80*((N:ℝ)+1)*α*formOf (full R) (lap f) ≤ (1.001/4) * (2*n*dir f f))
    (he : ∀ u x y, 80*α*|R u u x y| ≤ 0.000001)
    (hj : ∀ x, equal H β A x x ≤ 1)
    (hg : ∀ x y, |G x y - joint H β 4176 B A x y| ≤ 0.00001)
    (hl : (∑ t, pay t * bill H β α A t)/(8*0.62) +
      (0.831*0.62/8 + 0.00099) * vol n d ≤ mass window (spectral G)) :
    0.0009 * vol n d ^ 2 ≤ ∑ x, ∑ y, G x y := by
  apply zero_mode hn hu hd hb (estimate hm hi) (debit_bound ha he)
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

end Light
end Crystal
end Plaquette
