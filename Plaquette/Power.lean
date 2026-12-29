module

public import Plaquette.Estimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Upper bound at every positive temperature and vanishing mean absolute
correlation. The final shell sum uses the strategy of QXY/Power. -/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Plaquette

variable {n : ℕ}

def shiftArc (x : Site n) : Arc n ≃ Arc n :=
  ((Equiv.subRight x).prodCongr (Equiv.refl Bool)).prodCongr (Equiv.refl Bool)

theorem grad_shift (x : Site n) (f : Site n → ℝ) (a : Arc n) :
    gradient (fun z => f (z-x)) a = gradient f (shiftArc x a) := by
  rcases a with ⟨⟨z,i⟩,b⟩
  have h : z + step i - x = (z-x) + step i := by abel
  cases b <;> simp [gradient, src, dst, tip, shiftArc, h]

theorem energy_shift (x : Site n) (f : Site n → ℝ) :
    energy (fun z => f (z-x)) = energy f := by
  simp only [energy, grad_shift]
  exact Equiv.sum_comp (shiftArc x) fun a => gradient f a ^ 2

variable {P I E : Type} [Fintype E] (c : Cell P I E) {β : ℝ}

theorem eta_pos (hβ : 0 ≤ β) : 0 < eta c β := by
  have := budget_nonneg c
  unfold eta
  positivity

theorem eta_cost (hβ : 0 ≤ β) :
    2 * eta c β ≤ 1 ∧ 8 * (4 * β * budget c) * (2 * eta c β) ≤ 1 := by
  have h := mul_nonneg hβ (budget_nonneg c)
  have := budget_nonneg c
  unfold eta
  constructor <;> field_simp <;> linarith

variable [Fintype P] [DecidableEq P] [Fintype I]

theorem power_bound {k : Option ℕ} (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x y : Site n) :
    |corr c k β u w x y| ≤ (1 + (R (y-x) : ℝ)) ^ (-eta c β) := by
  let t := 2 * eta c β
  have he := eta_pos c hβ
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (eta_cost c hβ).1
  let f := shellField (n := n) (R (y-x)) t
  have hg : ∀ a, |gradient (fun z => f (z-x)) a| ≤ 1 := by
    intro a
    rw [grad_shift]
    exact shell_bound _ ht ht' _
  refine (corr_gauge c hk hβ u w x y _ hg).trans ?_
  rw [energy_shift, sub_self, Real.rpow_def_of_pos (by positivity)]
  unfold f
  rw [shell_height, Real.exp_le_exp]
  have hc : 0 ≤ 4 * β * budget c := by have := budget_nonneg c; positivity
  have hE := mul_le_mul_of_nonneg_right (shell_energy n (R (y-x)) t) hc
  have h₁ := mul_le_mul_of_nonneg_right (eta_cost c hβ).2
    (mul_nonneg ht (harmonic_nonneg (R (y-x))))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log (R (y-x))) he.le
  unfold t at hE h₁ ⊢
  linarith only [hE, h₁, h₂]

theorem corr_le_one {k : Option ℕ} (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x y : Site n) : |corr c k β u w x y| ≤ 1 := by
  refine (power_bound c hk hβ u w x y).trans ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr (eta_pos c hβ).le)

theorem mean_bound {k : Option ℕ} (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x : Site n) (d : ℕ) :
    meanAbs c n k β u w x ≤ (2 * (d : ℝ) + 1)^2 / (side n : ℝ)^2 +
      (1 + (d : ℝ)) ^ (-eta c β) := by
  let b := (1 + (d : ℝ)) ^ (-eta c β)
  have hb : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have bound (y : Site n) :
      |corr c k β u w x y| ≤ (if y-x ∈ ball n d then (1:ℝ) else 0) + b := by
    split
    · exact (corr_le_one c hk hβ u w x y).trans (le_add_of_nonneg_right hb)
    · next e =>
      have hd : d ≤ R (y-x) := by
        simp [ball] at e
        exact e.le
      rw [zero_add]
      refine (power_bound c hk hβ u w x y).trans ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
        (neg_nonpos.mpr (eta_pos c hβ).le)
  have hp : 0 < (side n : ℝ) := by unfold side; positivity
  rw [meanAbs, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  refine (sum_le_sum (fun y _ => bound y)).trans ?_
  have hs := Equiv.sum_comp (Equiv.subRight x) (fun z => if z ∈ ball n d then (1:ℝ) else 0)
  change (∑ i, if i - x ∈ ball n d then (1:ℝ) else 0) = _ at hs
  rw [sum_add_distrib, hs, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, card_univ, card_site, Nat.cast_pow, mul_comm _ b]
  exact add_le_add_left (by exact_mod_cast ball_card n d) _

theorem no_condensation (hβ : 0 ≤ β) (k : ℕ → Option ℕ) (hk : ∀ n, valid (Mode n P) (k n))
    (u w : ℕ → Fin 4 → P) (x : ∀ n, Site n) :
    Tendsto (fun n => meanAbs c n (k n) β (u n) (w n) (x n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le ?_), ?_⟩
  · unfold meanAbs; positivity
  intro a ha
  have htop : Tendsto (fun d : ℕ => 1 + (d : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := (tendsto_rpow_neg_atTop (eta_pos c hβ)).comp htop
  obtain ⟨d,hd⟩ := (he.eventually (gt_mem_nhds (half_pos ha))).exists
  have hs : Tendsto (fun n : ℕ => (side n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hn := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hs).const_div_atTop
    ((2 * (d : ℝ) + 1)^2)
  filter_upwards [hn.eventually (gt_mem_nhds (half_pos ha))] with n h
  exact (mean_bound c (hk n) hβ (u n) (w n) (x n) d).trans_lt
    ((add_lt_add h hd).trans_eq (add_halves _))

end Plaquette
