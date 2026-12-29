module

public import Plaquette.RouteOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Changing to pair units does not enlarge the local exponential moment, including the entropy of all possible orientations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

open Coarse.Choices

theorem combine_inj (k : Current n) : Function.Injective (fun u => combine u k) := by
  intro u v he
  funext e
  have hh := congrFun he e
  simp only [combine,Pi.add_apply] at hh
  omega

theorem combine_box (hu : u ∈ box A N) (hj : j ∈ box A 1) :
    combine u j ∈ box A (2*N+1) := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp hu
  obtain ⟨h₃,h₄⟩ := mem_box.mp hj
  refine mem_box.mpr ⟨combine_on h₁ h₃,fun e => ?_⟩
  have hh := abs_le.mp (h₂ e)
  have hr := abs_le.mp (h₄ e)
  simp only [combine,Pi.add_apply,abs_le]
  omega

theorem combine_stains (u j : Current n) : stains (combine u j) = stains j := by
  ext e
  simp only [stain_iff,combine,Pi.add_apply]
  have he : Even (u e + u e) := ⟨u e,rfl⟩
  apply not_congr
  exact ⟨fun h => by simpa using h.sub he,he.add⟩

theorem combine_bill (hd : 0 ≤ d) (u : Current n) (hj : j ∈ box A 1) :
    bill d A u ≤ bill d A (combine u j) := by
  refine prod_cost (fun _ _ => (Theta.toll_pos ..).le) fun e _ => Real.exp_le_exp.mpr ?_
  apply mul_le_mul_of_nonneg_right _ hd
  have hh : |u e| ≤ |combine u j e| := by
    have hv := abs_le.mp ((mem_box.mp hj).2 e)
    simp only [combine,Pi.add_apply]
    rcases le_total 0 (u e) with h|h
    · rw [abs_of_nonneg h]
      rcases h.eq_or_lt with h|h
      · rw [← h];exact abs_nonneg _
      exact le_trans (by omega) (le_abs_self _)
    rw [abs_of_nonpos h]
    rcases h.eq_or_lt with h|h
    · rw [h,neg_zero];exact abs_nonneg _
    exact le_trans (by omega) (neg_le_abs _)
  exact_mod_cast hh

theorem combine_sum (A : Part n) (N : ℕ) (f : Current n → ℝ) (hp : ∀ u, 0 ≤ f u) :
    (∑ u ∈ box A N, ∑ j ∈ box A 1, share A j * f (combine u j)) ≤
      ∑ v ∈ box A (2*N+1), f v := by
  let F (v j : Current n) := (if stains v = stains j then share A j else 0) * f v
  rw [sum_comm]
  refine le_trans (b:=∑ j ∈ box A 1, ∑ v ∈ box A (2*N+1), F v j) (sum_le_sum ?_) ?_
  · intro j hj
    have hs : (box A N).image (fun u => combine u j) ⊆ box A (2*N+1) := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact combine_box hu hj
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ =>
      mul_nonneg (by split <;> first | exact share_nn .. | exact le_rfl) (hp v)))
    rw [sum_image (combine_inj j).injOn]
    exact sum_le_sum fun u _ => le_of_eq (by simp [F,combine_stains])
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  simp only [F,← sum_mul]
  exact mul_le_of_le_one_left (hp v) (share_le ..)


end Veil
end Plaquette
