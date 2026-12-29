module

public import Plaquette.NonzeroHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Evaluate all integer site harmonics after any finite sequence of increments. Only the last functional tests neutrality. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic
variable {s : ℝ}

def onScale (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (j : ℕ) (m : Site n → ℤ) :=
  gasTerm s f u A m (reg n j) * closeHeat j (curl (realLetter s A)) (imagLetter s m)

theorem on_scale (hs : 0 < s) (f : Flow n) (u : Face n) (A : Flow n) (j : ℕ)
    (m : NeutralZ n) :
    onScale s f u A j m.val = planeGas (s^2) f u A m := by
  rw [onScale,closeHeat,ite_eq_left ((imag_empty hs m.val).mpr m.property),← split_gas,
    stock,add_sub_cancel,gas_eq hs]

theorem scale_vanish (hs : 0 < s) (f : Flow n) (u : Face n) (A : Flow n) (j : ℕ)
    {m : Site n → ℤ} (hm : ∑ x, m x ≠ 0) : onScale s f u A j m = 0 := by
  rw [onScale,closeHeat,ite_eq_right (mt (imag_empty hs m).mp hm),mul_zero]

theorem scale_hasSum {I : Type} {a : I → ℂ} (ha : Summable a) (hs : 0 < s)
    (J : Flow n) (A : I → Flow n) (j : ℕ) :
    HasSum (fun p : I × (Site n → ℤ) => a p.1 *
      onScale s (free J) (lift J) (A p.1) j p.2)
      (∑' q : I × NeutralZ n, a q.1 * planeGas (s^2) (free J) (lift J) (A q.1) q.2) := by
  let e : I × NeutralZ n → I × (Site n → ℤ) := fun p => ⟨p.1,p.2.val⟩
  have he : Function.Injective e := by
    rintro ⟨i,m⟩ ⟨i',m'⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hw : realWeight (s^2) (free J) ≠ 0 := Complex.exp_ne_zero _
  apply (he.hasSum_iff _).mp
  · have hs' := (paired_table (sq_pos_of_pos hs) ha J A).mul_left
      (realWeight (s^2) (free J))⁻¹
    have hx : Summable (fun q : I × NeutralZ n =>
        a q.1 * planeGas (s^2) (free J) (lift J) (A q.1) q.2) :=
      hs'.congr fun q => by rw [mul_left_comm,inv_mul_cancel_left₀ hw]
    convert hx.hasSum using 1
    funext p
    simp only [Function.comp_apply,e,on_scale hs]
  rintro ⟨i,m⟩ h
  have h₀ : ∑ x, m x ≠ 0 := fun hm => h ⟨(i,⟨m,hm⟩),rfl⟩
  dsimp only
  rw [scale_vanish hs _ _ _ _ h₀,mul_zero]

theorem scale_transform (n : ℕ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} {a : I → ℂ}, Summable a →
      ∀ (x y : Site n) (w : Winding) (A : I → Flow n) (j : ℕ),
        (∑' p : I × Sector x y w, a p.1*sectorPrice (s^2) (A p.1) p.2.val) =
          (c:ℂ) * realWeight (s^2) (field x y w) *
          ∑' p : I × (Site n → ℤ), a p.1 * onScale s (field x y w) (offset x y w) (A p.1) j p.2 := by
  obtain ⟨c,hc,h⟩ := poisson_signed n (sq_pos_of_pos hs)
  refine ⟨c,hc,fun {I a} ha x y w A j => ?_⟩
  rw [h ha]
  congr 1
  exact (scale_hasSum ha hs (realJ (wire x y w)) A j).tsum_eq.symm

end Height
end Plaquette
