module

public import Plaquette.TurnCurl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport of the integer frequencies, including complex conjugation at zero background. -/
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

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Pool
variable {F F' : Pool n α} {G G' : Pool n β}

variable {u v : Bond n} {w : Word n} {c : Bool}

def Respects (p₀ : Picture n) :=
  signed p₀.flip (p₀.value Complex.I) = signed p₀.mark Complex.I

theorem note_key (s : ℝ) (x : Site n) (m : ℤ) :
    key s (note x m) =
      (m,fun y => if y = x then ((↑(2*Real.pi*s*m:ℝ)):ℂ)*Complex.I else 0) := by
  refine Prod.ext ?_ ?_
  · simp [key,note,tag,Pi.single_apply]
  funext y
  by_cases h : y = x <;>
    simp [key,note,tag,imagLetter,realLetter,curl,pack,Jacobi.z,h]

theorem note_stamp (he : Respects π₀) (s : ℝ) (x : Site n) (m : ℤ) :
    key s (note (π₀.site x) (signed π₀.mark m)) = π₀.stamp (key s (note x m)) := by
  rw [note_key,note_key]
  refine Prod.ext rfl ?_
  funext z
  obtain ⟨y,rfl⟩ := π₀.site.surjective z
  simp only [Picture.stamp,Picture.frequency,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    π₀.site.injective.eq_iff,Equiv.symm_apply_apply]
  by_cases h : y=x
  · rw [ite_eq_left h,ite_eq_left h,map_mul,π₀.real]
    have h₀ (a b : ℂ) : signed π₀.flip (a*b) = a*signed π₀.flip b := by
      cases π₀.flip <;> simp [signed]
    rw [h₀,show signed π₀.flip (π₀.value Complex.I) = _ from he]
    cases π₀.mark <;> simp [signed]
  simp [h,signed]

def signedPerm (τ : Equiv.Perm α) (h : α → Bool) : Equiv.Perm (α × ℤ) where
  toFun u := (τ u.1,signed (h u.1) u.2)
  invFun v := (τ.symm v.1,signed (h (τ.symm v.1)) v.2)
  left_inv := by intro u; simp [sign_sq]
  right_inv := by intro u; simp [sign_sq]

theorem signed_set [Fintype α] (τ : Equiv.Perm α) (h : α → Bool)
    (hU : ∀ m : ℤ, -m ∈ U ↔ m ∈ U) :
    (signedPerm τ h).finsetCongr (univ ×ˢ U) = univ ×ˢ U := by
  ext u
  obtain ⟨x,rfl⟩ := (signedPerm τ h).surjective u
  rw [pass_mem]
  cases hb : h x.1 <;> simp [signedPerm,signed,hb,hU]

theorem signed_owner (τ : Equiv.Perm α) (h : α → Bool) :
    Preserves (signedPerm τ h) (owner _) := fun _ _ => τ.injective.eq_iff

end Pool

end Seed
end Plaquette
