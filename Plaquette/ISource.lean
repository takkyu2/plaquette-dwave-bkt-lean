module

public import Plaquette.IChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The chain starts at the normalized electron Laurent series with the exact charge-two coupling, including its constant term. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

theorem segment_zero (hx : 0 ≤ x) : segment x 0 = 1 := by simp [segment,ratio_zero hx]
theorem segment_even (x : ℝ) (k : ℤ) : segment x (-k) = segment x k := by
  by_cases h : Even k
  · obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp h
    rw [← mul_neg,segment_eq,segment_eq,ratio_symm]
  simp [segment,h]

theorem segment_four (x : ℝ) : Four (fun z => lamp x (2*z) / (I x 0:ℂ)) (segment x) := by
  intro z
  have h : Function.Injective (fun k : ℤ => 2*k) :=
    fun _ _ he => mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) he
  apply (h.hasSum_iff _).mp
  · refine (((lamp_four x) (2*z)).div_const (I x 0:ℂ)).congr_fun fun k => ?_
    simp only [Function.comp_apply,segment_eq,ratio,Complex.ofReal_div,Int.cast_mul,
      Int.cast_ofNat]
    ring_nf
  intro k hk
  have he : ¬Even k := by
    intro h
    obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
    exact hk ⟨j,hj.symm⟩
  simp [segment,he]

theorem segment_angle (x t : ℝ) :
    HasSum (fun j : ℤ => Complex.exp (t*Complex.I*j) * (segment x j:ℂ))
      ((Real.exp (x * Real.cos (2*t)):ℂ)/(I x 0:ℂ)) := by
  have h := segment_four x (t*Complex.I)
  dsimp only at h
  rw [show (2:ℂ)*(t*Complex.I) = (↑(2*t:ℝ):ℂ)*Complex.I by push_cast;ring,lamp_real] at h
  exact h

theorem base_even (a : ℝ) (k : ℤ) : Veil.pairBase a (-k) = Veil.pairBase a k := by
  by_cases h : Even k
  · obtain ⟨j,rfl⟩ := even_iff_two_dvd.mp h
    rw [← mul_neg,two_mul,two_mul,Veil.base_even,Veil.base_even]
    simp [Seed.Coat.base,Theta.bell]
  simp [Veil.pairBase,h]

end Circle
end Plaquette
