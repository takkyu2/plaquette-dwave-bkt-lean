module

public import Plaquette.ArborLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Area lost at the fixed corridors and the single unused boundary strip. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

variable {d : ℕ}

def blocks (d n : ℕ) := (univ : Finset (Index d n)).biUnion part

theorem blocks_card (d n : ℕ) : (blocks d n).card = 2*(rows d n)^2*d^2 := by
  rw [blocks,(spaced n d).count]
  simp only [part,Placement.count,sum_const,smul_eq_mul,card_univ,Index,Row,
    Fintype.card_prod,Fintype.card_fin]
  ring

theorem blocks_value {G : Errors d} (h : Consistent G F) (hF : Inputs F)
    (hl : 2*d^2 < side n) (N : ℕ) :
    finite (mask F) N (blocks d n) = openSum G N (patch d) ^ (rows d n)^2 := by
  rw [blocks,(spaced n d).value hF inside (fun i => by rw [part,Placement.count];exact hl)]
  simp only [part,h.open_eq,prod_const,card_univ,Index,Row,Fintype.card_prod,Fintype.card_fin,sq]

theorem row_bound (d n : ℕ) : rows d n * (d+2100) ≤ side n :=
  Nat.div_mul_le_self _ _

theorem row_rest (d n : ℕ) :
    side n ≤ (rows d n+1)*(d+2100) := by
  have he := Nat.mod_add_div (side n) (d+2100)
  have hm := Nat.mod_lt (side n) (show 0 < d+2100 by omega)
  rw [rows,spacing,Nat.add_mul,Nat.one_mul,Nat.mul_comm (side n / (d+2100))]
  omega

theorem row_loss (hd : 2100 ≤ d) (hl : 2*d^2 < side n) :
    0 ≤ (side n:ℝ) - (rows d n:ℝ)*d ∧
    ((side n:ℝ) - (rows d n:ℝ)*d)*d ≤ 2101*(side n:ℝ) := by
  have hv : (rows d n:ℝ)*((d:ℝ)+2100) ≤ side n := by exact_mod_cast row_bound d n
  have hw : (side n:ℝ) ≤ ((rows d n:ℝ)+1)*((d:ℝ)+2100) := by exact_mod_cast row_rest d n
  have hx : 2*(d:ℝ)^2 < side n := by exact_mod_cast hl
  have he : 2100 ≤ (d:ℝ) := by exact_mod_cast hd
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) (rows d n)]
  have ha := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) d)
  have hb := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) d)
  linarith [Nat.cast_nonneg (α:=ℝ) (rows d n)]

theorem area_loss (hd : 2100 ≤ d) (hl : 2*d^2 < side n) :
    let V := (side n:ℝ)^2
    let W := (rows d n:ℝ)^2*(d:ℝ)^2
    0 ≤ V - W ∧ (V - W)*d ≤ 4202*V := by
  obtain ⟨hu,hv⟩ := row_loss hd hl
  have ht : 0 ≤ (side n:ℝ)+(rows d n:ℝ)*d := by positivity
  constructor
  · linarith only [mul_nonneg hu ht]
  linarith only [mul_le_mul_of_nonneg_right hv ht,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (side n)) hu]


end Arbor
end Plaquette
