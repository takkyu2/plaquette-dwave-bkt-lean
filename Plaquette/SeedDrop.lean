module

public import Plaquette.SeedBond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The remaining cost of a unit shift is bounded away from zero even after an arbitrarily large first block. -/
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


def edgeRate (k : ℕ) (u : Bond n) :=
  1 - bil (reg n k) (curl (pin u)) (curl (pin u))

theorem touch_energy (x : Site n) (i : Bool) :
    bil (inverseL n) (along n i *ᵥ dot x) (along n i *ᵥ dot x) = 2 * Height.drop n := by
  rw [dot_along,bil,mulVec_sub,sub_dotProduct,dot_eq,dot_eq,Pi.sub_apply,Pi.sub_apply]
  change pole (x-step i) (x-step i) - pole x (x-step i) - (pole (x-step i) x - pole x x) = _
  rw [reciprocal (x-step i) x,Height.relocate (x-step i) (x-step i),
    Height.relocate x (x-step i),Height.relocate x x,sub_self,sub_sub_cancel,sub_self,← quarter n i]
  ring

theorem pin_energy (u : Bond n) :
    bil (inverseL n) (curl (pin u)) (curl (pin u)) = 2 * Height.drop n := by
  rcases u with ⟨x,_|_⟩
  · simpa [pin,curl,bil,mulVec_neg] using touch_energy x true
  simpa [pin,curl] using touch_energy x false

theorem edge_rate (k : ℕ) (u : Bond n) :
    edgeRate k u ∈ Set.Icc (1/2) 1 := by
  have hz : ∑ x, curl (pin u) x = 0 := centered_curl _
  have h₁ := stock_nonneg k hz
  rw [stock,bil_diff,pin_energy,Height.drop] at h₁
  have hn := reg_mono (Nat.zero_le k) (curl (pin u))
  have hp : 0 ≤ bil (reg n 0) (curl (pin u)) (curl (pin u)) := by
    rw [start_reg,bil,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [Set.mem_Icc,edgeRate]
  constructor
  · linarith only [h₁,one_div_nonneg.mpr (vol_pos n).le]
  linarith only [hn,hp]

end Seed
end Plaquette
