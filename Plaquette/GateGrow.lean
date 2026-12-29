module

public import Plaquette.GatePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform parity bound after revealing a seam. Only linearly many signs are changed in the uncontrolled background. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

variable {E : Type} [DecidableEq E] {A B U s : Finset E} {e : E}
    (F : Finset E → ℂ)

variable {D : Finset E} {M : ℝ} {N : ℕ}

def Forces (F : Finset E → ℂ) (D : Finset E) (N : ℕ) : Prop :=
  ∀ A : Finset E, A.card < N → parity A D = -1 →
    ∃ U : Finset E, U.card ≤ 4 ∧ parity A U = -1 ∧ ∀ t, F (t ∆ U) = F t

theorem parity_still (he : e ∉ D) : parity (insert e A) D = parity A D := by
  apply prod_congr rfl
  intro i hi
  simp [tag,show i ≠ e from by rintro rfl; contradiction]

theorem gate_grow (hM : 0 ≤ M) (hd : Disjoint A B) (hD : D ⊆ A ∪ B)
    (hb : B.card ≤ N) (hs : s.card ≤ 4*A.card) (hp : parity A D = -1)
    (hf : Forces F D N)
    (h : ∀ A t : Finset E, A.card = N → t.card ≤ 5*N → ‖probe F A t‖ ≤ M)
    (k : ℕ) (hk : A.card + k = N) :
    ‖gate F A B s‖ ≤ 2^k * (2^N * M) := by
  induction k generalizing A s with
  | zero =>
    rw [pow_zero,one_mul]
    exact gate_terminal F hM (by omega) hb (by omega) h
  | succ k ih =>
    obtain ⟨U,hc,hu,hg⟩ := hf A (by omega) hp
    let V := U \ (A ∪ B)
    have hv : V.card ≤ 4 := (card_le_card sdiff_subset).trans hc
    have aux (e : E) (he : e ∈ V) (t : Finset E) (ht : t.card ≤ s.card + V.card) :
        ‖gate F (insert e A) B t‖ ≤ 2^k * (2^N * M) := by
      have hn := (mem_sdiff.mp he).2
      obtain ⟨ha,heB⟩ := not_or.mp (mt mem_union.mpr hn)
      have hi := card_insert_of_notMem ha
      exact ih (disjoint_insert_left.mpr ⟨heB,hd⟩)
        (Subset.trans hD (union_subset_union (subset_insert e A) Subset.rfl))
        (by omega) (by rw [parity_still (mt (@hD e) hn),hp]) (by omega)
    have hi := gate_step F s V (disjoint_sdiff.symm.mono_right
      (show A ⊆ A ∪ B from subset_union_left)) aux
    rw [← gate_advance F hd hg hu] at hi
    have hr : (V.card:ℝ) ≤ 4 := by exact_mod_cast hv
    have ht := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (2:ℝ)^k * (2^N * M))
    rw [pow_succ]
    linarith

end Odd
end Plaquette
