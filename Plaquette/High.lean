module

public import Plaquette.Piece
public import Plaquette.LinkGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential clustering of charged pairs at high temperature,
including exact canonical projection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Plaquette

namespace Net

variable {n : ℕ}

theorem root_bound (x : Site n) {f : Finset (Bond n) → ℂ} (C : ℝ)
    (h : ∀ s ∈ roots x, ‖f s‖ ≤ C * mass x s) :
    ‖∑ s ∈ roots x, f s‖ ≤ C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [← Finset.mul_sum,total_mass,mul_one]

theorem reach {x y : Site n} {s t : Finset (Bond n)}
    (ht : t ⊆ s) (h : Walk (t ∪ outside x s) x y) : R (y-x) ≤ s.card := by
  have w := h.mono (union_subset_union ht (Subset.refl _))
  refine w.distance_comp.trans (card_le_card ?_)
  intro e he
  obtain ⟨he,hw⟩ := mem_comp.mp he
  exact (mem_union.mp he).elim id fun ho => False.elim
    ((mem_outside.mp ho).1 (union_walk (Subset.refl _) hw))

end Net
open Net

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) {k : Option ℕ} {n : ℕ} {β : ℝ}

theorem physical_symm (k : Option ℕ) (β : ℝ) (n : ℕ) :
    (untwisted (localGen c k β n) (edgeGen c k β)).IsSymm := by
  rw [physical_gen]
  exact (block_symm k (H_symm c n)).smul _

def control (n : ℕ) (k : Option ℕ) (β : ℝ) :=
  Controlled (localGen c k β n) (edgeGen c k β)

theorem elementary_control (n : ℕ) (k : Option ℕ) (hβ : 0 ≤ β)
    (hh : hot (β * budget c)) : control c n k β :=
  control_hot (physical_symm c k β n) (mul_nonneg hβ (budget_nonneg c)) hh
    (edgeGen_bound c k β hβ)

theorem hot_piece (hk : valid (Mode n P) k) (hh : control c n k β)
    (p r : Fin 4 → P) (x y : Site n) (s : Finset (Bond n))
    {a : LinkField n} (ha : ∀ e, ‖a e‖ ≤ eps n) :
    ‖piece (localGen c k β n) (edgeGen c k β) (block k (observable p r x y)) x s a‖ ≤
      96 * (1/2 : ℝ)^R (y-x) * Z k (H c n) β * mass x s := by
  by_cases hd : R (y-x) ≤ s.card
  · let := sector_nonempty hk
    have h := piece_bound (physical_symm c k β n) hh
      ((observable_bound p r x y).restrict (e := (Subtype.val : States P n k → _))
        Subtype.val_injective) x s ha hd
    rw [physical_gen,mul_right_comm] at h
    exact h
  · have he : piece (localGen c k β n) (edgeGen c k β)
        (block k (observable p r x y)) x s a = 0 := by
      unfold piece mob
      apply sum_eq_zero
      intro t ht
      dsimp only
      rw [trace_zero_disconnected c k β p r _ a (fun w => hd (reach (mem_powerset.mp ht) w)),
        mul_zero]
    rw [he,norm_zero]
    have := Z_pos c hk β
    have := mass_pos x s
    positivity

theorem exponential_of_control (hk : valid (Mode n P) k) (hh : control c n k β)
    (p r : Fin 4 → P) (x y : Site n) :
    |corr c k β p r x y| ≤ 96 * (1/2 : ℝ)^R (y-x) := by
  have h := root_bound x
    (f := fun s => piece (localGen c k β n) (edgeGen c k β)
      (block k (observable p r x y)) x s 0)
    _ (fun s _ => hot_piece c hk hh p r x y s (by simp [le_of_lt (eps_pos n)]))
  rw [group_total,linkTrace_zero,physical_gen,Complex.norm_real,Real.norm_eq_abs] at h
  rw [corr,thermal,abs_div,abs_of_pos (Z_pos c hk β),div_le_iff₀ (Z_pos c hk β)]
  exact h

theorem exponential_bound (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (hh : β * budget c ≤ 1 / 1048576)
    (p r : Fin 4 → P) (x y : Site n) :
    |corr c k β p r x y| ≤ 96 * (1/2 : ℝ)^R (y-x) :=
  exponential_of_control c hk (elementary_control c n k hβ hh) p r x y

end Plaquette
