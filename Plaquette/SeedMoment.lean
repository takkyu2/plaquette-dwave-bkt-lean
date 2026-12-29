module

public import Plaquette.SeedDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Evaluate the evolved unit shift as a single exponential and read its second moment at either endpoint. -/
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

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}

variable {i l : Bool} {u v : Bond n} {m₀ : ℤ}


def gaussian (s c : ℝ) (m : ℤ) := Real.exp (-c*(m:ℝ)^2/(2*s^2))
def atEdge (s : ℝ) (u : Bond n) (m : ℤ) := (s⁻¹ * (m:ℝ)) • curl (pin u)

theorem key_digit (s : ℝ) (u : Bond n) (m : ℤ) :
    key s (digit u m) = tag 0 (atEdge s u m) 0 := by
  have h : Jacobi.z (0 : Site n → ℤ) = 0 := by funext; simp [Jacobi.z]
  simp [key,digit,realLetter,imagLetter,h,curl_smul,smul_smul,atEdge]

theorem digit_cost (u : Bond n) (m : ℤ) : Height.cost (digit u m).1 = (m:ℝ)^2 := by
  change Height.cost ((m:ℝ) • pin u) = _
  rw [Height.cost,smul_edge,edge_smul,← Height.cost,pin_cost]; ring

theorem digit_heat (k : ℕ) (s : ℝ) (u : Bond n) (m : ℤ) :
    roll 0 k (letter s 0 0 (digit u m)) =
      (gaussian s (edgeRate k u) m:ℂ) • mon (tag 0 (atEdge s u m) 0) := by
  rw [letter_exp,key_digit,roll,map_smul,evolve_unit,smul_smul,mul_assoc,
    ← cook_sum (reg_symm ..) (part_symm ..),part,add_sub_cancel,tag,
    cook_real (reg_symm ..),digit_cost,← Complex.ofReal_exp,← Complex.ofReal_mul,← Real.exp_add]
  unfold gaussian
  congr 3
  rw [atEdge,bil_smul,edgeRate]
  ring

theorem digit_dipole (hs : 6 < side n) (i : Bool) (ho : o ∈ seats (x,i)) :
    dipole o (atEdge s (x,i) m₀) false = if i then s⁻¹ * (m₀:ℝ) else 0 := by
  have ht : R (x-o) ≤ 1 := seats_close (head_seat (x,i)) ho
  have hh (l : Bool) := first_affine o x false l (by omega)
  rw [atEdge,dipole_smul,Pi.smul_apply,smul_eq_mul]
  cases i <;> simp [dipole,pin,curl,hh,neg_dotProduct]

theorem digit_amplitude (k : ℕ) (hs : 6 < side n) (ho : o ∈ seats (x,i)) :
    Test.amplitude (roll 0 k (letter s 0 0 (digit (x,i) m₀))) o false false =
      if i then (↑(gaussian s (edgeRate k (x,i)) m₀ * ((m₀:ℝ)^2/s^2)):ℂ) else 0 := by
  rw [Test.amplitude,digit_heat,act_smul,act_mon,Test.second,neutralOnly,ite_eq_left (by rfl),
    moment_tag,digit_dipole hs _ ho]
  cases i <;> simp [dipole]
  ring_nf
  simp

end Seed
end Plaquette
