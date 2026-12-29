module

public import Plaquette.JadeLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One-site deletion controls the full real signed sum by the exterior of each pinned component. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

variable {f : Part n → ℝ}

def Safe (f : Part n → ℝ) (S : Part n) :=
  0 < total f S ∧ ∀ B ⊆ S, total f B * paid B ≤ total f S * paid S

theorem frontier (hx : e ∈ A) (S : Part n) :
    exterior (near n) S A ⊆ S.erase e := by
  intro b hb
  obtain ⟨h₁,h₂⟩ := mem_exterior.mp hb
  exact mem_erase.mpr ⟨fun he => h₂ e hx (by rw [he]; exact (near n).self _),h₁⟩

theorem Safe.off (h : Safe f (S.erase e))
    (hx : e ∈ S) (ha : A ⊆ S) (he : e ∈ A) :
    total f (exterior (near n) S A) ≤ limit A * total f (S.erase e) := by
  have ht := h.2 _ (frontier he S)
  have hv : paid (S.erase e) ≤ paid S := by
    have hp := (charged hx).trans
      (mul_le_of_le_one_left (paid_pos S).le (by linarith [Seed.Coat.leak_pos]))
    exact hp
  apply (mul_le_mul_iff_of_pos_right (paid_pos (exterior (near n) S A))).mp
  refine ht.trans ((mul_le_mul_of_nonneg_left (hv.trans (charge ha)) h.1.le).trans_eq ?_)
  ring

theorem Gentle.local_step (h : Gentle n f) (hx : e ∈ S) (ih : ∀ V ⊂ S, Safe f V) :
    (1-2*Seed.Coat.leak) * total f (S.erase e) ≤ total f S := by
  have hd := ih _ (erase_ssubset hx)
  have hp := h.pay e S
  have hl : ∑ A ∈ pinned (near n) S e,
      -(f A * total f (exterior (near n) S A)) ≤ 2*Seed.Coat.leak * total f (S.erase e) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hd.1.le)
    rw [sum_mul]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨hs,he,_⟩ := mem_pinned.mp hA
    have hh := ih _ (exterior_lt (G:=near n) hs ⟨e,he⟩)
    rw [← neg_mul,mul_assoc]
    exact mul_le_mul (neg_le_abs _) (hd.off hx hs he) hh.1.le (abs_nonneg _)
  rw [sum_neg_distrib] at hl
  linarith only [hl,(h.1.restrict (subset_univ S)).pin e]

end Angular
end Plaquette
