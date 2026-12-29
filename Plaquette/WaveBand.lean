module

public import Plaquette.HypGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite symmetric ranges, with the parity of the outer pair controlled exactly. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}


def band (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)
@[simp] theorem mem_band : m ∈ band n ↔ |m| ≤ (n:ℤ) :=
  mem_Icc.trans abs_le.symm
@[simp] theorem zero_band (n : ℕ) : 0 ∈ band n := by simp
@[simp] theorem neg_band : -m ∈ band n ↔ m ∈ band n := by simp

theorem band_mono (h : n ≤ i) : band n ⊆ band i :=
  fun _ hx => mem_band.mpr ((mem_band.mp hx).trans (by exact_mod_cast h))

theorem band_next (n : ℕ) :
    band (n+1) = insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (band n)) := by
  ext x
  simp only [band,mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
  omega

theorem sum_next (n : ℕ) (f : ℤ → ℝ) (he : ∀ i, f (-i) = f i) :
    ∑ i ∈ band (n+1), f i = 2*f ((n:ℤ)+1) + ∑ i ∈ band n, f i := by
  rw [band_next,sum_insert,sum_insert,he]
  · ring
  · simp only [band,mem_Icc];omega
  simp only [mem_insert,band,mem_Icc];omega

def signal (t q : ℝ) (m : ℤ) := jump t m * (m:ℝ)^2 * bell q m

theorem signal_even (t q : ℝ) (m : ℤ) : signal t q (-m) = signal t q m := by
  simp [signal,jump_neg,bell]

theorem signal_slope (t q : ℝ) (m : ℤ) :
    signal t q m = signAt m * slope t q m := by rw [signal,jump,bell,slope];ring

theorem sign_step (n : ℕ) (t q : ℝ) :
    ∑ i ∈ band (2*(n+1)), signal t q i =
      2*(slope t q (2*n+1)-slope t q (2*n+1+1)) + ∑ i ∈ band (2*n), signal t q i := by
  rw [show 2*(n+1) = 2*n+1+1 by omega,sum_next _ _ (signal_even t q),
    sum_next _ _ (signal_even t q),signal_slope,signal_slope]
  have h₀ : signAt (↑(2*n+1:ℕ)+1) = -1 := ite_eq_left (by omega)
  have h₁ : signAt (↑(2*n:ℕ)+1) = 1 := ite_eq_right (by omega)
  rw [h₀,h₁]
  push_cast
  ring

end Theta
end Plaquette
