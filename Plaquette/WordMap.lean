module

public import Plaquette.SeedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At zero background only two algebraic checks on a frequency are needed for covariance. -/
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

variable {π₀ : Picture n} {σ : Equiv.Perm α}


theorem letter_exp (s : ℝ) (w : Word n) :
    letter s 0 0 w =
      (Complex.exp ((↑(-Height.cost w.1/(2*s^2):ℝ)):ℂ) * cook (reg n 0) (key s w)) • mon (key s w) := by
  simp only [letter,gasTerm,bare,key,cook_eq (reg_symm ..),edge,dotProduct_zero,
    Pi.zero_apply,sum_const_zero,zero_div,zero_sub,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,neg_div]

theorem letter_map (p : Picture n) (s : ℝ) (w v : Word n)
    (hx : key s v = p.stamp (key s w)) (hf : Height.cost v.1 = Height.cost w.1) :
    letter s 0 0 v = p.send (letter s 0 0 w) := by
  rw [letter_exp,letter_exp,hx,p.send_smul,p.send_atom,p.heat (p.keeps_reg 0),hf,
    map_mul,p.expo,p.real]

structure Rename (s : ℝ) (H : Contact α) (L : α → Label n) (E : Finset α)
    (W : α → Word n) (c : α → ℂ) (e : α → ℕ) (p : Picture n) (σ : Equiv.Perm α) : Prop where
  allowed : σ.finsetCongr E = E
  place : ∀ i, L (σ i) = p.label (L i)
  pair : Preserves σ H
  rank : ∀ i ∈ E, e (σ i) = e i
  value : ∀ i ∈ E, c (σ i) = p.value (c i)
  moves : ∀ i ∈ E, key s (W (σ i)) = p.stamp (key s (W i))
  gram : ∀ i ∈ E, ∀ l ∈ E, edge (W (σ i)).1 (W (σ l)).1 = edge (W i).1 (W l).1

end Seed
end Plaquette
