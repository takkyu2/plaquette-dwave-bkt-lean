module

public import Plaquette.TurnGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The discrete curl transforms as the signed scalar on the dual frame. The tagged real frequencies follow. -/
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

theorem expand_curl (I : Flow n) (x : Site n) :
    curl I x = ∑ u : Bond n, curl (pin u) x * I u.2 u.1 := by
  have hx (u : Bond n) : curl (pin u) x = rot (dot x) u.2 u.1 := by
    rw [← dot_eq x (curl _),← rot_adj,edge_comm,pin_edge]
  simp only [hx,← bond_sum,rot_adj,dot_eq]

theorem turn_curl (I : Flow n) (x : Site n) :
    curl (turn p₀ I) (p₀.site x) = signed p₀.flip (curl I x) := by
  rw [expand_curl,expand_curl,← Equiv.sum_comp (onBond p₀)]
  cases h : p₀.flip
  · refine sum_congr rfl fun u _ => ?_
    rw [curl_sign,turn_on,h]
    cases direction p₀ u.2 <;> simp [signed]
  rw [signed,ite_eq_left rfl,← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [curl_sign,turn_on,h]
  cases direction p₀ u.2 <;> simp [signed]

theorem tag_real (s : ℝ) (I : Flow n) :
    key s (I,0) = (0,fun x => (↑(s⁻¹*curl I x:ℝ):ℂ)) := by
  have h : Jacobi.z (0 : Site n → ℤ) = 0 := by funext; simp [Jacobi.z]
  simp [key,tag,imagLetter,realLetter,curl_smul,h]
  funext; simp [pack]

theorem turn_stamp (I : Flow n) (s : ℝ) :
    key s (turn p₀ I,0) = p₀.stamp (key s (I,0)) := by
  rw [tag_real,tag_real]
  refine Prod.ext ?_ ?_
  · simp [Picture.stamp,signed]
  funext x
  obtain ⟨z,rfl⟩ := p₀.site.surjective x
  simp only [Picture.stamp,Picture.frequency,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Equiv.symm_apply_apply,p₀.real,turn_curl]
  cases p₀.flip <;> simp [signed]

end Pool

end Seed
end Plaquette
