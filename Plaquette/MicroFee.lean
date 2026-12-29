module

public import Plaquette.WordFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At unit resolution the unweighted absolute sum pays for every required real and imaginary atom. -/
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

def mass (φ : Face n) := ∑ x, |φ x|
def weight (I : Flow n) := ∑ i, mass (I i)

theorem mass_nonneg (φ : Face n) : 0 ≤ mass φ := sum_nonneg fun _ _ => abs_nonneg _
theorem weight_nonneg (I : Flow n) : 0 ≤ weight I := sum_nonneg fun _ _ => mass_nonneg _
theorem mass_scale (φ : Face n) (c : ℝ) : mass (c • φ) = |c| * mass φ := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]
theorem weight_scale (I : Flow n) (c : ℝ) : weight (c • I) = |c| * weight I := by
  simp only [weight,Pi.smul_apply,mass_scale,Finset.mul_sum]

theorem mass_sum (φ : Face n) : ∑ x, φ x • dot x = φ := by
  funext x
  simp [dot,Pi.single_apply]

theorem lives_mass (g : Lives X (margin 0) φ) (l : List Bool) (hl : l.length ≤ 2) :
    AtScale X (margin 0) (lengthR 0) l.length (derivs l φ) (mass φ) := by
  have hc (x : Site n) (_ : x ∈ univ) :
      AtScale X (margin 0) (lengthR 0) l.length (φ x • derivs l (dot x)) |φ x| := by
    by_cases hx : φ x = 0
    · rw [hx,abs_zero,zero_smul];exact .null
    simpa [lengthR,spanR] using (AtScale.atom (r:=lengthR 0) (g x hx) l le_rfl hl).mul (φ x)
  have ht : ∑ x, φ x • derivs l (dot x) = derivs l φ := by
    clear hc hl
    induction l with
    | nil => exact mass_sum _
    | cons i l ih =>
      simp only [derivs,List.foldr_cons,← mulVec_smul,← mulVec_sum]
      unfold derivs at ih
      rw [ih]
  rw [← ht]
  exact AtScale.sum hc

theorem lives_curl (g : Reaches X (margin 0) I) :
    AtScale X (margin 0) (lengthR 0) 1 (curl I) (weight I) := by
  rw [weight,Fintype.sum_bool]
  exact (lives_mass (g true) [false] (by simp)).sub (lives_mass (g false) [true] (by simp))

theorem Local.paid (g : Local X w) (s : ℝ) :
    Paid s 0 X (key s w) (∑ x, w.2 x) (realLetter s w.1) (imagLetter s w.2)
      (weight (realLetter s w.1)) (mass (imagLetter s w.2)) :=
  ⟨rfl,imag_mass ..,g.reach _,lives_curl (g.reach s),lives_mass (g.lives s) [] (by simp)⟩

end Seed
end Plaquette
