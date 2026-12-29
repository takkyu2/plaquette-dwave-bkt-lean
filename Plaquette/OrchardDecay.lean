module

public import Plaquette.OrchardLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Influence decays by a factor of at least two per layer of the contact graph. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


def agree (G : Contact α) (D : Finset α) (K : ℕ) (δ : ℝ) (u v : α → ℂ) : ℕ → α → Prop
  | 0,x => ‖u x-v x‖ ≤ δ
  | m+1,x => ‖u x-v x‖ ≤ δ ∧ (hood G D x).card ≤ K ∧
      ∀ y ∈ hood G D x, agree G D K δ u v m y

def residual (K : ℕ) (δ : ℝ) (m : ℕ) := 16*K*δ+4*(1/2:ℝ)^m

omit [DecidableEq α] in
theorem spent (hu : live G u D) (hx : x ∈ D) (hK : (hood G D x).card ≤ K)
    (hδ : 0 ≤ δ) (m : ℕ) :
    4*∑ y ∈ hood G D x, (2*δ+‖u y‖*residual K δ m) ≤ residual K δ (m+1) := by
  have ht := Sparse.small hu x hx
  change (∑ y ∈ hood G D x, ‖u y‖) ≤ 1/16 at ht
  have hp : 0 ≤ residual K δ m := by unfold residual; positivity
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.sum_mul]
  have hl := mul_le_mul_of_nonneg_right ht hp
  have hc := mul_le_mul_of_nonneg_right
    (show ((hood G D x).card:ℝ) ≤ K by exact_mod_cast hK) hδ
  unfold residual at hl ⊢
  rw [pow_succ]
  linarith only [hl,hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hδ,
    show 0 ≤ (1/2:ℝ)^m by positivity]

theorem far (hu : live G u D) (hv : live G v D) (hδ : 0 ≤ δ)
    (hx : x ∈ D) (h : agree G D K δ u v m x) (ha : A ⊆ D) :
    ‖ins G u A x-ins G v A x‖ ≤ 2*δ + ‖u x‖*residual K δ m := by
  induction m generalizing A x with
  | zero =>
    refine (no_layers hu hv ha (by simpa only [agree] using h)).trans ?_
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [residual,pow_zero,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  | succ m ih =>
    rw [agree] at h
    obtain ⟨hd,hn,he⟩ := h
    exact (increase hu hv ha hx hd (fun y => 2*δ+‖u y‖*residual K δ m)
      (fun y hy _ hz => ih (mem_hood.mp hy).1 (he y hy) hz)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (spent hu hx hn hδ m) (norm_nonneg _)))

theorem short (hu : live G u D) (hv : live G v D) (hδ : 0 ≤ δ)
    (hx : x ∈ D) (h : agree G D K δ u v m x) (ha : A ⊆ D) :
    ‖ins G u A x-ins G v A x‖ ≤ 2*δ + residual K δ m := by
  have hl : ‖u x‖ ≤ 1 := (Sparse.point hu hx).trans (by norm_num)
  exact (far hu hv hδ hx h ha).trans
    (add_le_add le_rfl (mul_le_of_le_one_left (by unfold residual;positivity) hl))

end Orchard
end Polymer
end Plaquette
