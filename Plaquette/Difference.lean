module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed differences on finite sets. Each mandatory edge gains a factor 2/R
by the disk Schwarz lemma. No sign or independence is assumed. -/

@[expose] public section
noncomputable section

open Finset Metric

namespace Plaquette

variable {E : Type} [DecidableEq E] {s u : Finset E} {i : E}
  {f g : Finset E → ℂ}

/-- The weight assigned to an exact support. -/
def mob (f : Finset E → ℂ) (s : Finset E) : ℂ :=
  ∑ t ∈ s.powerset, (-1 : ℂ)^(s.card-t.card) * f t

omit [DecidableEq E] in
@[simp] theorem mob_empty (f : Finset E → ℂ) : mob f ∅ = f ∅ := by simp [mob]

omit [DecidableEq E] in
theorem mob_congr (h : ∀ t ⊆ s, f t = g t) : mob f s = mob g s := by
  exact sum_congr rfl fun t ht => by rw [h _ (mem_powerset.mp ht)]

theorem mob_insert (f : Finset E → ℂ) (hi : i ∉ s) :
    mob f (insert i s) = mob (fun t => f (insert i t)) s - mob f s := by
  rw [mob, sum_powerset_insert hi, mob, mob, sub_eq_neg_add, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
  · have := card_le_card (mem_powerset.mp ht)
    rw [card_insert_of_notMem hi, show s.card+1-t.card = s.card-t.card+1 by omega,
      pow_succ', mul_assoc, neg_one_mul]
  · have h := mem_powerset.mp ht
    rw [card_insert_of_notMem hi, card_insert_of_notMem (mt (@h i) hi), Nat.add_sub_add_right]

theorem mob_union (f : Finset E → ℂ) (h : Disjoint s u) :
    ∑ v ∈ u.powerset, mob f (s ∪ v) = mob (fun t => f (t ∪ u)) s := by
  induction u using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i u hi ih =>
    obtain ⟨hs,hu⟩ := disjoint_insert_right.mp h
    have he (v : Finset E) (hv : v ∈ u.powerset) :
        mob f (s ∪ insert i v) = mob (fun t => f (insert i t)) (s ∪ v) - mob f (s ∪ v) := by
      rw [union_insert, mob_insert]
      exact fun e => (mem_union.mp e).elim hs (fun e' => hi ((mem_powerset.mp hv) e'))
    rw [sum_powerset_insert hi, sum_congr rfl he, sum_sub_distrib, add_sub_cancel, ih _ hu]
    simp only [union_insert]

omit [DecidableEq E] in
theorem mob_total (s : Finset E) (f : Finset E → ℂ) :
    ∑ t ∈ s.powerset, mob f t = f s := by
  classical
  simpa using mob_union (s := ∅) (u := s) f (by simp)

section Disks
variable [Fintype E]

/-- Keep the background outside s. Choose the edges t within s. -/
def setBits (s t : Finset E) (v : E → ℂ) (a : E) : ℂ :=
  if a ∈ s then (if a ∈ t then 1 else 0) else v a

def diffAt (s : Finset E) (F : (E → ℂ) → ℂ) (v : E → ℂ) : ℂ :=
  mob (fun t => F (setBits s t v)) s

omit [Fintype E] in
theorem diffAt_insert (hi : i ∉ s) (F : (E → ℂ) → ℂ) (v : E → ℂ) :
    diffAt (insert i s) F v =
      diffAt s F (Function.update v i 1) - diffAt s F (Function.update v i 0) := by
  unfold diffAt
  rw [mob_insert _ hi]
  refine congrArg₂ (· - ·) (mob_congr fun t ht => ?_) (mob_congr fun t ht => ?_) <;>
    apply congrArg F <;> funext a
  · by_cases ha : a = i <;> simp [ha, setBits, hi, Function.update]
  · have hi' := mt (@ht i) hi
    by_cases ha : a = i <;> simp [ha, setBits, hi, hi', Function.update]

theorem diffAt_holo {F : (E → ℂ) → ℂ} (hF : Differentiable ℂ F) (s : Finset E)
    (v : E → ℂ) (i : E) :
    Differentiable ℂ (fun z => diffAt s F (Function.update v i z)) := by
  unfold diffAt mob
  apply Differentiable.fun_sum
  intro t _
  apply Differentiable.const_mul
  refine hF.comp (f := fun z : ℂ => setBits s t (Function.update v i z)) ?_
  rw [differentiable_pi]
  intro j
  by_cases hj : j ∈ s
  · simp only [setBits, ite_eq_left hj]; exact differentiable_const _
  by_cases hij : j = i
  · subst j
    simp only [setBits, ite_eq_right hj, Function.update_self]
    exact differentiable_id
  simp only [setBits, ite_eq_right hj, Function.update_of_ne hij]
  exact differentiable_const _

theorem disk_step {R M : ℝ} (hR : 1 < R) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ M) :
    ‖g 1 - g 0‖ ≤ 2 / R * M := by
  have hm : Set.MapsTo g (ball 0 R) (closedBall (g 0) (2*M)) := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h z hz.le)
      (h 0 (by rw [norm_zero]; linarith)))
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.differentiableOn hm
    (show (1 : ℂ) ∈ ball 0 R by simpa)
  rw [dist_eq_norm, dist_zero_right, norm_one, mul_one] at hh
  exact hh.trans_eq (by ring)

theorem diffAt_bound {F : (E → ℂ) → ℂ} (hF : Differentiable ℂ F)
    {M R : ℝ} (hR : 1 < R) (s : Finset E) (v : E → ℂ)
    (h : ∀ w : E → ℂ, (∀ j ∈ s, ‖w j‖ ≤ R) → (∀ j ∉ s, w j = v j) → ‖F w‖ ≤ M) :
    ‖diffAt s F v‖ ≤ (2/R)^s.card * M := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simpa [diffAt, show setBits ∅ ∅ v = v by ext; simp [setBits]] using
      h v (by simp) (by simp)
  | @insert i s hi ih =>
    rw [diffAt_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    apply disk_step hR (diffAt_holo hF s v i)
    intro z hz
    apply ih
    intro w hw ho
    apply h w
    · intro j hj
      rcases mem_insert.mp hj with rfl | e
      · rw [ho _ hi, Function.update_self]; exact hz
      exact hw _ e
    · intro j hj
      rw [mem_insert, not_or] at hj
      rw [ho _ hj.2, Function.update_of_ne hj.1]

end Disks

end Plaquette
