module

public import Plaquette.Elm
import Mathlib.Tactic.FieldSimp

/-! Polynomial elimination of the unwanted levels. Degeneracy is allowed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Plaquette.Lattice
namespace Elm

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Sq J} {x y : J → ℝ} {e c : ℝ}

structure Invariant (A : Sq J) (P : (J → ℝ) → Prop) : Prop where
  sub : ∀ {x y}, P x → P y → P (x-y)
  scale : ∀ {x}, P x → ∀ z : ℝ, P (z • x)
  next : ∀ {x}, P x → P (A *ᵥ x)

variable {P : (J → ℝ) → Prop}

theorem trim (h : A.IsSymm) (hp : Invariant A P) (hx : P x) (e : ℝ) (s : Finset J) :
    ∃ y, P y ∧ (∀ i, level h i = e → read h y i = read h x i) ∧
      ∀ i ∈ s, level h i ≠ e → read h y i = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,fun _ _ => rfl,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨y,hy,he,hz⟩ := ih
    by_cases hm : level h j = e
    · refine ⟨y,hy,he,?_⟩
      intro i hi hn
      exact hz i ((mem_insert.mp hi).resolve_left (by rintro rfl; contradiction)) hn
    let a := level h j
    let z := (e-a)⁻¹ • (A *ᵥ y - a • y)
    have hd (i : J) : read h z i = (e-a)⁻¹ * ((level h i-a)*read h y i) := by
      simp only [z,read,mulVec_smul,mulVec_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      change (e-a)⁻¹ * (read h (A *ᵥ y) i - a*read h y i) = _
      rw [on_A,sub_mul]
      rfl
    refine ⟨z,hp.scale (hp.sub (hp.next hy) (hp.scale hy a)) _,?_,?_⟩
    · intro i hi
      have hne : e - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
      rw [hd,hi,inv_mul_cancel_left₀ hne,he i hi]
    intro i hi hn
    rcases mem_insert.mp hi with rfl|hh
    · rw [hd,show level h i = a from rfl,sub_self,zero_mul,mul_zero]
    rw [hd,hz i hh hn,mul_zero,mul_zero]

end Elm
end Plaquette
