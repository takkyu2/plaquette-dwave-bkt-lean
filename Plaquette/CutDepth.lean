module

public import Plaquette.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The last admissible step exists at every sufficiently large volume, for each fixed harmonic winding. -/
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

theorem step_larger (d : ℕ) (hd : 4003 ≤ lengthR d) (m : ℕ) :
    m < spanR (levels d m) := by
  have hd' : 1 ≤ d := by
    by_contra! he
    rw [show d=0 by omega] at hd
    norm_num [lengthR,spanR] at hd
  have hh : m ≤ levels d m :=
    (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hd')
  exact (Nat.lt_two_pow_self).trans_le (span_mono hh)

def below (n d : ℕ) (u : Winding) (m : ℕ) :=
  belt u * lengthR (levels d m) ≤ side n

theorem last_below (hd : 4003 ≤ lengthR d) (ha : below n d u a) :
    ∃ m, a ≤ m ∧ below n d u m ∧ (side n:ℝ) ≤ belt u * lengthR d * lengthR (levels d m) := by
  have he : ∃ m, ¬ below n d u m := by
    refine ⟨side n,fun h => ?_⟩
    have hp := step_larger d hd (side n)
    have hl : (side n:ℝ) < lengthR (levels d (side n)) := by unfold lengthR; exact_mod_cast hp
    exact (hl.trans_le (le_mul_of_one_le_left (lengthR_pos _).le (belt_one u))).not_ge h
  have hs := Nat.find_spec he
  have hp : a < Nat.find he := by
    by_contra! hh
    exact hs ((mul_le_mul_of_nonneg_left (length_mono (levels_mono d hh))
      (zero_le_one.trans (belt_one u))).trans ha)
  have h₁ : Nat.find he - 1 < Nat.find he := by omega
  have hj : below n d u (Nat.find he - 1) := by
    by_contra hv
    exact (Nat.find_min he h₁) hv
  refine ⟨_,show a ≤ Nat.find he - 1 by omega,hj,?_⟩
  rw [mul_assoc,← length_next,Nat.sub_add_cancel (by omega)]
  exact (lt_of_not_ge hs).le

theorem below.comply (a₀ : below n d u m) :
    lengthR (levels d m) ≤ side n ∧ shortBand n (levels d m) u := by
  have hh := lengthR_pos (levels d m)
  refine ⟨(le_mul_of_one_le_left hh.le (belt_one u)).trans a₀,?_⟩
  intro i
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (belt_bound u i) hh.le).trans a₀

theorem close_ends (ha : (side n:ℝ) ≤ belt u*lengthR d*lengthR (levels d m))
    (hb : (belt u*lengthR d)^2 * width U m ≤ E) (hU : 0 ≤ U) :
    ends n (levels d m) m U E := by
  have hp : 0 ≤ width U m := by unfold width; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) hp) ?_
  rw [mul_pow,mul_right_comm,mul_comm]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end Coarse
end Plaquette
