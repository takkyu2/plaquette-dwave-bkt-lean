module

public import Plaquette.Background
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! On every lifted patch the two central differences depend only on the prescribed slope. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {f g φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ} {z : Tagged n}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background

theorem lifted.local_eq (a : D.lifted s j X ψ) (c : D.lifted s j X φ)
    (hx : Near X (margin j+10) x) (i : Bool) :
    ψ (x-step i) - ψ x = φ (x-step i) - φ x := by
  have hh (l : Bool) : rot ψ l x = rot φ l x :=
    ((a x hx).1 l).trans ((c x hx).1 l).symm
  cases i
  · simpa only [rot,ite_true,back_at] using hh true
  simpa only [rot,Bool.false_eq_true,ite_false,Pi.neg_apply,back_at,neg_inj] using hh false

theorem lifted.central_eq (a : D.lifted s j X ψ) (c : D.lifted s j X φ)
    (ho : o ∈ X) (i : Bool) :
    central o i ⬝ᵥ ψ = central o i ⬝ᵥ φ := by
  have h₁ := a.local_eq c (x:=o) ⟨o,ho,by simp [R_zero]⟩ i
  have h₂ := a.local_eq c ((step_near o i).mono
    (show 1 ≤ margin j+10 by omega) (singleton_subset_iff.mpr ho)) i
  rw [add_sub_cancel_right] at h₂
  simp only [Height.central_eq,smul_dotProduct,smul_eq_mul,sub_dotProduct,dot_eq]
  linarith

def EqualOn (ψ φ : Face n) (u : Test.Z n) := pairWith ψ u = pairWith φ u

theorem EqualOn.sub (a : EqualOn ψ φ U) {V : Test.Z n} (c : EqualOn ψ φ V) :
    EqualOn ψ φ (U-V) := by
  unfold EqualOn pairWith at *
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,a,c]

theorem EqualOn.add (a : EqualOn ψ φ U) {V : Test.Z n} (c : EqualOn ψ φ V) :
    EqualOn ψ φ (U+V) := by
  unfold EqualOn pairWith at *
  simp only [Pi.add_apply,add_mul,sum_add_distrib,a,c]

theorem EqualOn.pulse (a : EqualOn ψ φ U) :
    shiftBy ψ (Test.pulse U) = shiftBy φ (Test.pulse U) := by
  have b : pairWith ψ (-U) = pairWith φ (-U) := by
    unfold EqualOn pairWith at *
    simp [neg_mul,a]
  unfold EqualOn at a
  simp only [Test.pulse,map_sub,map_smul,map_one,map_add,shift_atom,character,a,b]

theorem lifted.same (a : D.lifted s j X ψ) (c : D.lifted s j X φ)
    (ho : o ∈ X) (i : Bool) : EqualOn ψ φ (basis o i) := by
  simp only [EqualOn,basis,pair_value,a.central_eq c ho,zero_dotProduct]
end Background

end Coarse
end Plaquette
