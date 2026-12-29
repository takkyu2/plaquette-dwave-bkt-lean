module

public import Plaquette.WordFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact shift of an initial frequency on a lifted patch. Only the integer nature of each site harmonic is used. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {w v : Word n}

variable {D : Background n}
variable (g : Local X w) (a : D.lifted s 0 X ψ)
include g a

theorem shift_real :
    curl (realLetter s w.1) ⬝ᵥ ψ = edge w.1 D.field/s^2 := by
  have he : edge w.1 (rot ψ) = edge w.1 (s⁻¹ • D.field) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
    by_cases hx : w.1 i x = 0
    · simp [hx]
    rw [(a x ((g.real i x hx).mono (by omega) (Subset.refl _))).1 i]
    rfl
  rw [dotProduct_comm,← rot_adj,edge_comm,realLetter,smul_edge,he,edge_smul]
  ring

theorem shift_imag :
    ∃ k : ℤ, imagLetter s w.2 ⬝ᵥ ψ = 2*Real.pi*((k:ℝ) - Jacobi.z w.2 ⬝ᵥ D.offset) := by
  have hc (x : Site n) : ∃ k : ℤ, s*(Jacobi.z w.2 x*ψ x) + Jacobi.z w.2 x*D.offset x = k := by
    by_cases hx : Jacobi.z w.2 x = 0
    · exact ⟨0,by simp [hx]⟩
    obtain ⟨k,hk⟩ := (a x ((g.imag x hx).mono (by omega) (Subset.refl _))).2
    refine ⟨w.2 x*k,?_⟩
    rw [Int.cast_mul,← hk];unfold Jacobi.z;ring
  choose k hk using hc
  refine ⟨∑ x, k x,?_⟩
  have hi := Finset.sum_congr (s₁:=univ) rfl (fun x _ => hk x)
  rw [sum_add_distrib,← Finset.mul_sum] at hi
  rw [imagLetter,smul_dotProduct,smul_eq_mul,Int.cast_sum]
  unfold dotProduct
  rw [← hi]
  ring

theorem shift_bare :
    bare s D.field D.offset w.1 w.2 = bare s 0 0 w.1 w.2 * character ψ (key s w) := by
  obtain ⟨k,hk⟩ := shift_imag g a
  rw [bare,bare,character,key,tag,pair_value,shift_real g a,hk,edge_zero,dotProduct_zero,
    ← Complex.exp_add]
  have he : Complex.exp ((k:ℂ)*(2*Real.pi*Complex.I)) = 1 := by
    rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,_root_.one_zpow]
  conv_lhs => rw [← mul_one (Complex.exp _),← he,← Complex.exp_add]
  congr 1; push_cast;ring

theorem shift_letter :
    letter s D.field D.offset w = shiftBy ψ (letter s 0 0 w) := by
  rw [letter,letter,map_smul,shift_atom,smul_smul,gasTerm,gasTerm,shift_bare g a]
  congr 1
  ring

end Seed
end Plaquette
