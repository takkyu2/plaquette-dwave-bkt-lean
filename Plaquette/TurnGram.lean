module

public import Plaquette.BondFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport the real current inner product and the incidence sign of each unit edge. -/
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

variable (p₀ : Picture n)

theorem bond_sum (I J : Flow n) :
    edge I J = ∑ u : Bond n, I u.2 u.1 * J u.2 u.1 := by
  rw [Fintype.sum_prod_type,sum_comm]; rfl

theorem turn_gram (I J : Flow n) : edge (turn p₀ I) (turn p₀ J) = edge I J := by
  rw [bond_sum,bond_sum,← Equiv.sum_comp (onBond p₀)]
  refine sum_congr rfl fun u _ => ?_
  rw [turn_on,turn_on]
  cases direction p₀ u.2 <;> simp [signed]

theorem pin_entry (u v : Bond n) :
    pin u v.2 v.1 = if u = v then 1 else 0 := by
  by_cases he : u.2 = v.2
  · simp [pin,he,dot,Pi.single_apply,Prod.ext_iff,eq_comm (a:=v.1) (b:=u.1)]
  simp [pin,he,Prod.ext_iff]

theorem turn_scalar (u : Bond n) (m : ℤ) :
    turn p₀ ((m:ℝ) • pin u) =
      ((signed (direction p₀ u.2) m:ℤ):ℝ) • pin (onBond p₀ u) := by
  funext i x
  obtain ⟨y,he⟩ := (onBond p₀).surjective (x,i)
  change turn p₀ ((m:ℝ) • pin u) (x,i).2 (x,i).1 =
    (((signed (direction p₀ u.2) m:ℤ):ℝ) • pin (onBond p₀ u)) (x,i).2 (x,i).1
  rw [← he,turn_on,Pi.smul_apply,Pi.smul_apply,pin_entry,
    Pi.smul_apply,Pi.smul_apply,pin_entry]
  simp only [(onBond p₀).injective.eq_iff]
  by_cases h : u=y
  · rw [h];cases direction p₀ y.2 <;> simp [signed]
  simp [h,signed]

theorem curl_pin (u : Bond n) (x : Site n) :
    curl (pin u) x =
      signed (!u.2) (dot (u.1-step (!u.2)) x - dot u.1 x) := by
  rcases u with ⟨z,_|_⟩ <;> simp [pin,curl,dot_along,signed]

theorem curl_sign (u : Bond n) (x : Site n) :
    curl (pin (onBond p₀ u)) (p₀.site x) =
      signed p₀.flip (signed (direction p₀ u.2) (curl (pin u) x)) := by
  rw [curl_pin,curl_pin,on_tail,on_head,show (onBond p₀ u).2 = p₀.dir u.2 from rfl]
  unfold direction
  cases p₀.rev (!u.2) <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,p₀.pole] <;>
    cases p₀.flip <;> cases p₀.dir u.2 <;> cases u.2 <;> simp [signed]

end Pool

end Seed
end Plaquette
