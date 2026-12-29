module

public import Plaquette.StellarCone
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Reduce the row check to the 140 classes under permutations of the neighbours. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

def arm (e : Equiv.Perm Leg) : Hub → Hub := Option.map e
def turn (e : Equiv.Perm Leg) (a : Pin) : Pin := (arm e a.1,a.2)

theorem turn_inj (e : Equiv.Perm Leg) : Function.Injective (turn e) := by
  rintro ⟨_|a,u⟩ ⟨_|b,v⟩ h <;> simp [turn,arm] at h ⊢ <;> exact h

theorem switched_turn (e : Equiv.Perm Leg) (x : X) (a b : Pin) :
    switched (x ∘ turn e) a b = switched x (turn e a) (turn e b) ∘ turn e := by
  funext p
  simp [switched,(turn_inj e).eq_iff]

theorem four_sum {R : Type} [AddCommMonoid R] (f : Leg → R) :
    ∑ i, f i = f (false,false) + f (false,true) + f (true,false) + f (true,true) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

theorem score_turn (e : Equiv.Perm Leg) (x : X) (i : Leg) :
    score (x ∘ turn e) i = score x (e i) := rfl

theorem witness_turn (e : Equiv.Perm Leg) (n : ℕ) (x : X) :
    witness n (x ∘ turn e) = witness n x := by
  have h := Equiv.sum_comp e (score x)
  rw [four_sum,four_sum] at h
  have a : word (x ∘ turn e) = word x := by
    unfold word
    simp only [score_turn,show code (x ∘ turn e) none = code x none by rfl]
    omega
  simp only [witness,digit,a]

theorem move_turn (e : Equiv.Perm Leg) (n : ℕ) (x : X) (a b : Pin) :
    move (witness n) (x ∘ turn e) a b =
    move (witness n) x (turn e a) (turn e b) := by
  simp only [move,switched_turn,witness_turn,Function.comp_apply]

theorem core_turn (e : Equiv.Perm Leg) (n : ℕ) (x : X) (a z : ℤ) (i : Hub) :
    core a z (witness n) (x ∘ turn e) i = core a z (witness n) x (arm e i) := by
  simp only [core,move_turn,witness_turn]
  rfl

theorem rim_turn (e : Equiv.Perm Leg) (n : ℕ) (x : X) (c : Charges ℤ) (i : Leg) :
    rim c (witness n) (x ∘ turn e) i = rim c (witness n) x (e i) := by
  simp only [rim,move_turn,witness_turn,core_turn]
  rfl

theorem row_turn (e : Equiv.Perm Leg) (n : ℕ) (x : X) (c : Charges ℤ) :
    row c (witness n) (x ∘ turn e) = row c (witness n) x := by
  have he := Equiv.sum_comp e (rim c (witness n) x)
  rw [four_sum,four_sum] at he
  simp only [row,witness_turn,core_turn,rim_turn,show arm e none = none by rfl]
  omega

def measure (x : X) := 3*score x (false,false) + 2*score x (false,true) + score x (true,false)

theorem test_ok {c : Charges ℤ} {n : ℕ} (h : test c n = true) (x : X) :
    0 ≤ row c (witness n) x := by
  suffices aux : ∀ k, ∀ y : X, measure y = k → 0 ≤ row c (witness n) y from aux _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    have go (a b : Leg) (hlt : measure (y ∘ turn (Equiv.swap a b)) < measure y) :
        0 ≤ row c (witness n) y := by
      rw [← row_turn (Equiv.swap a b)]
      exact ih _ (hlt.trans_eq hy) _ rfl
    by_cases ha : score y (false,false) ≤ score y (false,true)
    · by_cases hb : score y (false,true) ≤ score y (true,false)
      · by_cases hc : score y (true,false) ≤ score y (true,true)
        · exact test_ordered h y ⟨ha,hb,hc⟩
        · apply go (true,false) (true,true)
          simp [measure,score_turn,Equiv.swap_apply_def]
          omega
      · apply go (false,true) (true,false)
        simp [measure,score_turn,Equiv.swap_apply_def]
        omega
    · apply go (false,false) (false,true)
      simp [measure,score_turn,Equiv.swap_apply_def]
      omega

end Stellar
end Plaquette
