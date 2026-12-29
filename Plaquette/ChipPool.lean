module

public import Plaquette.Chip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only one matching edge can be affected in a single update. The two choices used at its two ends need not be independent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {B H : ℝ} {p : ℕ}

variable {s : V → Seen J} {forbid : V → Finset J} {π₀ : V → Equiv.Perm J} {X : Finset V}

def reload (forbid : V → Finset J) (π₀ : V → Equiv.Perm J) (X : Finset V)
    (s : V → Seen J) (i : J) (v : V) :=
  if v ∈ X then hit (forbid v) (π₀ v i) (s v) else s v

def stake (X : Finset V) (δ H : ℝ) (s : V → Seen J) := ∑ v ∈ X, risk δ H (s v)

def chips (I : Finset E) (ends : E → Finset V) (δ H : ℝ) (s : V → Seen J) :=
  ∏ e ∈ I, stake (ends e) δ H s

variable (h : Rates J p δ H)
include h

omit [DecidableEq V] [DecidableEq J] in
theorem Rates.stake_nn (X : Finset V) (s : V → Seen J) : 0 ≤ stake X δ H s :=
  sum_nonneg fun v _ => h.pos.le.trans (h.risk_le (s v)).1

omit [DecidableEq E] [DecidableEq V] [DecidableEq J] in
theorem Rates.chips_nn (I : Finset E) (ends : E → Finset V) (s : V → Seen J) :
    0 ≤ chips I ends δ H s := prod_nonneg fun _ _ => h.stake_nn _ _

omit h [Fintype J] in
theorem reload_far {Y : Finset V} (hd : Disjoint X Y) (i : J) :
    stake X δ H (reload forbid π₀ Y s i) = stake X δ H s := by
  refine sum_congr rfl fun v hv => ?_
  simp [reload,disjoint_left.mp hd hv]

theorem Rates.reload_sum (hf : ∀ v, (forbid v).card ≤ p)
    (π₀ : V → Equiv.Perm J) (X Y : Finset V) (s : V → Seen J) :
    ∑ i, stake X δ H (reload forbid π₀ Y s i) ≤ Fintype.card J * (H+1) * stake X δ H s := by
  unfold stake
  rw [mul_sum,sum_comm]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ Y
  · simp only [reload,ite_eq_left hv]
    rw [Equiv.sum_comp (π₀ v) (fun i => risk δ H (hit (forbid v) i (s v)))]
    exact h.next (hf v) (s v)
  simp only [reload,ite_eq_right hv,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (h.pos.le.trans (h.risk_le _).1) (by linarith [h.tilt])) (by positivity)

theorem Rates.pay (hf : ∀ v, (forbid v).card ≤ p) (hi : Picked A ends T I)
    {e : E} (he : e ∈ A) (π₀ : V → Equiv.Perm J) (s : V → Seen J) :
    ∑ i, chips I ends δ H (reload forbid π₀ (ends e) s i) ≤
      Fintype.card J * (H+1) * chips I ends δ H s := by
  by_cases hx : ∃ f ∈ I, e ∈ star A ends f
  · obtain ⟨f,hf',h₀⟩ := hx
    have hv : ∀ i, chips I ends δ H (reload forbid π₀ (ends e) s i) =
        stake (ends f) δ H (reload forbid π₀ (ends e) s i) * chips (I.erase f) ends δ H s := by
      intro i
      rw [chips,← mul_prod_erase _ _ hf',chips]
      congr 1
      refine prod_congr rfl fun g hg => reload_far ?_ i
      have ht := mem_erase.mp hg
      by_contra hk
      exact disjoint_left.mp (hi.2.2.1 g ht.2 f hf' ht.1) (mem_star.mpr ⟨he,hk⟩) h₀
    simp_rw [hv]
    rw [← sum_mul,chips,chips,← mul_prod_erase _ _ hf',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.reload_sum hf π₀ _ _ _) (h.chips_nn _ _ _)
  have hv : ∀ i, chips I ends δ H (reload forbid π₀ (ends e) s i) =
      chips I ends δ H s := by
    intro i
    exact prod_congr rfl fun f h₁ => reload_far (not_not.mp fun hh =>
      hx ⟨f,h₁,mem_star.mpr ⟨he,hh⟩⟩) i
  simp_rw [hv]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (h.chips_nn _ _ _)
    (by linarith [h.tilt])) (by positivity)

end Beads
end Plaquette
