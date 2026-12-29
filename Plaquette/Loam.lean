module

public import Plaquette.WireLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform field changes tested against both neutral and charged atoms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


def tiny (j : ℕ) (δ : ℝ) (ψ : Face n) :=
  ∀ x, |ψ x| ≤ δ/4*(lengthR j)⁻¹^2

theorem tiny.one (hψ : tiny j δ ψ) (i : Bool) (x : Site n) :
    |ψ (x-step i) - ψ x| ≤ δ/2*(lengthR j)⁻¹^2 :=
  (abs_sub ..).trans (by linarith only [hψ x,hψ (x-step i)])

theorem tiny.pair {f : Face n} {p : ℝ} (hψ : tiny j δ ψ) (hd : 0 ≤ δ)
    (a : AtScale X (margin j) (lengthR j) d f p) :
    |f ⬝ᵥ ψ| ≤ δ*p := by
  have hp : 0 < (lengthR j)⁻¹ := inv_pos.mpr (lengthR_pos j)
  have hl : (lengthR j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by unfold lengthR; exact_mod_cast span_pos j)
  have he := mul_le_of_le_one_left hp.le hl
  rw [← sq] at he
  induction a with
  | null => simp
  | @atom x hx is hl' hu =>
    match is with
    | [] =>
      simpa [derivs,dot_eq] using (show |ψ x| ≤ δ from
        (hψ x).trans (by linarith only [hd,mul_le_mul_of_nonneg_left (he.trans hl) hd]))
    | [i] =>
      simpa [derivs,dot_along,sub_dotProduct,dot_eq] using
        (show |ψ (x-step i) - ψ x| ≤ δ*(lengthR j)⁻¹ from
          (hψ.one i x).trans (by linarith only [mul_le_mul_of_nonneg_left he hd,mul_nonneg hd hp.le]))
    | [i,l] =>
      have hw : |ψ (x-step l-step i) - ψ (x-step l) - (ψ (x-step i)-ψ x)| ≤
          δ*(lengthR j)⁻¹^2 := (abs_sub ..).trans (by linarith only [hψ.one i (x-step l),hψ.one i x])
      simpa [derivs,dot_along,mulVec_sub,sub_dotProduct,dot_eq] using hw
    | _::_::_::_ => simp at hu
  | add _ _ ih ig =>
    rw [add_dotProduct,mul_add]
    exact (abs_add_le ..).trans (add_le_add ih ig)
  | mul _ t ih =>
    rw [smul_dotProduct,smul_eq_mul,abs_mul,mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | raise _ he ih => exact ih.trans (mul_le_mul_of_nonneg_left he hd)

theorem tiny.value {z : Tagged n} {m : ℤ} {η : Face n} {p q : ℝ}
    (hψ : tiny j δ ψ) (hd : 0 ≤ δ) (a : Paid s j X z m I η p q) :
    ‖pairWith ψ z.2‖ ≤ δ*(p+q) := by
  rw [a.write,tag,pair_value,mul_add]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (hψ.pair hd a.realPart) (hψ.pair hd a.imagPart)

end Loam
end Coarse
end Plaquette
