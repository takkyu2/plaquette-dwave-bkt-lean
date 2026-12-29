module

public import Plaquette.SplitDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Separation of the large and small supports by polydisks, with no factorial loss in volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads

variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype V]
    {A : Finset E} {ends : E → Finset V} {F : Finset E → (V → ℂ) → ℂ}

def enabled (U : Finset V) (v : V) : ℂ := if v ∈ U then 1 else 0

omit [Fintype V] in
theorem enabled_le {U : Finset V} {R : ℝ} (h : 1 ≤ R) (v : V) :
    ‖enabled U v‖ ≤ R := by
  unfold enabled
  split <;> simp <;> linarith

omit [DecidableEq E] in
theorem decompose (F : Finset E → (V → ℂ) → ℂ) (A : Finset E) :
    mob (fun D => F D 1) A =
      ∑ U ∈ (univ : Finset V).powerset, mob (fun D => mob (fun T => F D (enabled T)) U) A := by
  simp only [mob_cross (F:=fun D T => F D (enabled T))]
  rw [mob_total]
  rw [show enabled (univ : Finset V) = 1 by ext; simp [enabled]]

omit [DecidableEq E] in
theorem large {U : Finset V} {C R : ℝ} (hR : 1 < R)
    (hd : ∀ D ⊆ A, Differentiable ℂ (F D))
    (hb : ∀ D ⊆ A, ∀ w, (∀ v, ‖w v‖ ≤ R) → ‖F D w‖ ≤ C) :
    ‖mob (fun D => mob (fun T => F D (enabled T)) U) A‖ ≤
      2^A.card * ((2/R)^U.card * C) := by
  apply mob_le
  intro D hD
  have hh := diffAt_bound (hd D hD) hR U 0 (M:=C) (by
    intro w hw ho
    apply hb D hD
    intro v
    by_cases hv : v ∈ U
    · exact hw _ hv
    rw [ho _ hv,Pi.zero_apply,norm_zero]
    linarith)
  rw [diffAt] at hh
  apply le_trans _ hh
  refine le_of_eq (congrArg Norm.norm (mob_congr fun T hT => ?_))
  congr 1
  funext v
  by_cases hv : v ∈ U
  · simp [setBits,enabled,hv]
  simp [enabled,setBits,hv,mt (@hT v) hv]

def Few (A : Finset E) (ends : E → Finset V)
    (F : Finset E → (V → ℂ) → ℂ) (δ : ℝ) : Prop :=
  ∀ T : Finset V, 64*T.card ≤ A.card →
    ∀ I ⊆ A, (∀ e ∈ I, Disjoint (ends e) T) →
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint (star A ends e) (star A ends f)) →
      A.card ≤ 64*I.card → ∀ D ⊆ A \ I,
        ‖mob (fun U => F (D ∪ U) (enabled T)) I‖ ≤ δ^A.card

omit [Fintype V] in
theorem small {U : Finset V} {δ : ℝ} (hs : Sparse A ends)
    (hf : Few A ends F δ) (hu : 64*U.card ≤ A.card) (hδ : 0 ≤ δ) :
    ‖mob (fun D => mob (fun T => F D (enabled T)) U) A‖ ≤
      2^A.card * (2^A.card * δ^A.card) := by
  rw [mob_cross U A (fun D T => F D (enabled T))]
  refine (mob_le (M:=2^A.card * δ^A.card) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  intro T hT
  have ht := card_le_card hT
  obtain ⟨I,hi,hg,hd,hc⟩ := induced hs T (by omega)
  exact (along hi (hf T (by omega) I hi hg hd hc)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)) (by positivity))

end Beads
end Plaquette
