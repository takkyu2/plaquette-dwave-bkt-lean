module

public import Plaquette.ElmCondense
public import Plaquette.GroundYang
public import Plaquette.PetalStack
public import Plaquette.NutSquare
public import Plaquette.Planes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A d-wave eigenmode in the full two-electron density of the square crystal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Ash
open Crystal Iris.Solid Elm
set_option synthInstance.maxSize 4096
variable {n d : ℕ} {g δ c β : ℝ}

abbrev rule (p : Electron n d × Electron n d) :=
  p.1.2.2 < p.2.2.2 ∨ (p.1.2.2 = p.2.2.2 ∧ order p.1 < order p.2)

def probe (n d : ℕ) := ∑ x : Grid n d, totalPair 64 x

theorem shape (n d : ℕ) : TypeB (Nut.sq n d 64) (relabel n d 64) (probe n d) := by
  constructor
  · intro b
    unfold probe
    refine Commute.sum_right _ _ _ fun x _ => ?_
    unfold totalPair
    refine Commute.smul_right (Commute.sum_right _ _ _ fun i _ => ?_) _
    exact D_spin order order_injective Nut.independent b (fun j => (x,i,j))
  intro b
  simp only [probe,map_sum,average,Finset.smul_sum]

def SquareMode (μ : Op (Electron n d) →ₗ[ℝ] ℝ) (c : ℝ) :=
  Condensed μ makePair (probe n d) (Nut.sq n d 64) (relabel n d 64) (512*(volume n d-1)*c)

variable {μ : Op (Electron n d) →ₗ[ℝ] ℝ}

theorem square (hm : Preserves μ (plain (squares 64 δ g) g n d)) (hl : Law μ)
    (hc : 0 < c) (hn : 0 < n)
    (h : ∀ x y : Grid n d, x ≠ y → c ≤ μ (totalPair 64 x * (totalPair 64 y)ᵀ)) :
    SquareMode μ c := by
  have hv : 1 < volume n d := by
    rw [Layer.volume_count]
    apply one_lt_pow₀ _ hn.ne'
    unfold Flow.length
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hr : Orients (rule (n:=n) (d:=d)) := basis_exact
  refine condense hr hl hm Nut.spin_square (fun b => stack b δ g n d 64)
    (probe n d) (shape n d) (waveD n d) (wave_apply n d) ?_ ?_ ?_
  · rw [wave_weight]
    exact div_pos (volume_pos _ _) (by norm_num)
  · exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hv)) hc
  rw [wave_weight]
  exact le_trans (by exact le_of_eq (by ring)) (uniform_weight hl h)

end Ash
end Plaquette
