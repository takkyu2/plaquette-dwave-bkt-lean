module

public import Plaquette.GateAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Grow the set of forced odd edges at a vertex with an odd revealed degree. The other signs remain arbitrary. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

variable {E : Type} [DecidableEq E] {A B U s : Finset E} {e : E}
    (F : Finset E → ℂ)

theorem gate_step {M : ℝ} (s V : Finset E)
    (hu : Disjoint V A)
    (h : ∀ e ∈ V, ∀ t : Finset E, t.card ≤ s.card + V.card →
      ‖gate F (insert e A) B t‖ ≤ M) :
    ‖gate F A B (s ∆ V) - gate F A B s‖ ≤ V.card * M := by
  induction V using Finset.induction_on generalizing s with
  | empty => simp [no_flips]
  | @insert e V he ih =>
    obtain ⟨ha,hd⟩ := disjoint_insert_left.mp hu
    rw [card_insert_of_notMem he] at h ⊢
    have hs : (s ∆ {e}).card ≤ s.card + 1 := by simpa using size_flip s {e}
    have hi := ih (s ∆ {e}) hd (fun a hx t ht =>
      h _ (mem_insert_of_mem hx) t (by omega))
    have hx := h e (mem_insert_self ..) s (by omega)
    rw [gate_odd F _ ha] at hx
    rw [flip_insert' s he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (gate F A B (s ∆ {e})) _).trans
      (add_le_add hi hx)

theorem gate_terminal {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (ha : A.card = N) (hb : B.card ≤ N)
    (hs : s.card ≤ 4*N) (h : ∀ A t : Finset E, A.card = N → t.card ≤ 5*N → ‖probe F A t‖ ≤ M) :
    ‖gate F A B s‖ ≤ (2:ℝ)^N * M := by
  unfold gate
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ B.powerset, M := by
      refine sum_le_sum fun t ht => h _ _ ha ?_
      have := card_le_card (mem_powerset.mp ht)
      have := size_flip s t
      omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) hM

end Odd
end Plaquette
