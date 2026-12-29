module

public import Plaquette.WireDebit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choosing the depth at a fixed winding, with scale ratios independent of the volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}

open Harmonic Background Filter Topology
variable {u : Winding} {f : ℕ}

def levels (d i : ℕ) := d*(i+1)

theorem levels_mono {i l : ℕ} (d : ℕ) (hh : i ≤ l) :
    levels d i ≤ levels d l := Nat.mul_le_mul_left _ (by omega)

theorem length_add (d j : ℕ) : lengthR (d+j) = lengthR d * lengthR j := by
  simp [lengthR,spanR,pow_add]

theorem length_mono {a c : ℕ} (h : a ≤ c) : lengthR a ≤ lengthR c := by
  unfold lengthR
  exact_mod_cast span_mono h

theorem length_one (j : ℕ) : 1 ≤ lengthR j := by
  unfold lengthR
  exact_mod_cast span_pos j

theorem length_next (d i : ℕ) : lengthR (levels d (i+1)) = lengthR d * lengthR (levels d i) := by
  rw [show levels d (i+1) = d+levels d i by unfold levels;ring,length_add]

theorem wide_of_jump (hd : 4003 ≤ lengthR d) (hb : lengthR (d+j) ≤ side n) :
    Wide n j (d+j) (lengthR d) := by
  have hd' : 4003 ≤ spanR d := by unfold lengthR at hd; exact_mod_cast hd
  have hf : 4003*spanR j ≤ spanR (d+j) := by
    unfold spanR at *
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hd'
  have h₁ : spanR (d+j) ≤ side n := by unfold lengthR at hb; exact_mod_cast hb
  exact ⟨⟨by linarith,length_add _ _,h₁,by have := span_pos j;omega⟩,hf⟩

theorem wide_schedule (hd : 4003 ≤ lengthR d) (hb : lengthR (levels d m) ≤ side n) :
    Wide n 0 (levels d 0) (lengthR d) ∧
    ∀ i < m, Wide n (levels d i) (levels d (i+1)) (lengthR d) := by
  constructor
  · have hh := (length_mono (levels_mono d (Nat.zero_le m))).trans hb
    simpa [levels] using (wide_of_jump (j:=0) hd (by simpa [levels] using hh))
  intro i hi
  have hh := (length_mono (levels_mono d hi)).trans hb
  rw [show levels d (i+1) = d+levels d i by unfold levels;ring] at hh ⊢
  exact wide_of_jump hd hh

def Calibrated (n d m : ℕ) (u : Winding) (U V E : ℝ) :=
  0 < m ∧ lengthR (levels d m) ≤ side n ∧ shortBand n (levels d m) u ∧
  ends n (levels d m) m U E ∧ ends n (levels d m) m V E

def belt (u : Winding) : ℝ := 20000*(|(u false:ℝ)|+|(u true:ℝ)|+1)

theorem belt_bound (u : Winding) (i : Bool) : 20000*(|(u i:ℝ)|+1) ≤ belt u := by
  unfold belt
  cases i <;> linarith [abs_nonneg (u true:ℝ),abs_nonneg (u false:ℝ)]

theorem belt_one (u : Winding) : 1 ≤ belt u := by
  unfold belt; linarith [abs_nonneg (u true:ℝ),abs_nonneg (u false:ℝ)]

end Coarse
end Plaquette
