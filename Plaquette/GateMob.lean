module

public import Plaquette.GateEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Read the full alternating sum at once, with all inactive edges retained. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology Harmonic Seed.Coat
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F G : (E → ℂ) → ℂ} {a b : Freq E → ℂ} {C L c R ξ δ ε x : ℝ} {k : ℕ}

theorem Reads.sub (hf : Reads A F a) (hg : Reads A G b) :
    Reads A (fun z => F z - G z) (fun j => a j - b j) := by
  obtain ⟨a',ha,he⟩ := hf
  obtain ⟨b',hb,hf⟩ := hg
  refine ⟨a'-b',⟨?_,?_⟩,fun j => by simp [he,hf]⟩
  · intro z
    simpa only [Pi.sub_apply,mul_sub] using (ha.series z).sub (hb.series z)
  intro j hj
  by_cases h : a' j = 0
  · exact hb.support j fun hx => hj (by simp [h,hx])
  exact ha.support j h

theorem read_mob {H : Finset E → (E → ℂ) → ℂ} {f : Finset E → Freq E → ℂ}
    (h : ∀ D ⊆ I, Reads A (H D) (f D)) :
    Reads A (fun z => mob (fun D => H D z) I) (fun j => mob (fun D => f D j) I) := by
  induction I using Finset.induction_on generalizing H f with
  | empty => simpa using h ∅ le_rfl
  | @insert e I he ih =>
    simp only [mob_insert _ he]
    exact (ih (H:=fun D => H (insert e D)) (f:=fun D => f (insert e D))
      (fun _ hD => h _ (insert_subset_insert e hD))).sub
      (ih (fun _ hD => h _ (hD.trans (subset_insert _ _))))

theorem read_correction {H : Finset E → (E → ℂ) → ℂ} {f : Finset E → Freq E → ℂ}
    (x : ℝ) (h : ∀ D ⊆ A, Reads D (H D) (f D)) :
    Reads A (fun z => correction (fun e => ray x (z e)) (fun D => H D z) A)
      (fun j => correction (fun e => ↑(Circle.segment x (j e))) (fun D => f D j) A) := by
  apply read_mob (H:=fun D z => pad (fun e => ray x (z e)) (fun D => H D z) A D)
    (f:=fun D j => pad (fun e => ↑(Circle.segment x (j e))) (fun D => f D j) A D)
  intro D hD
  have hh := (h D hD).mul (read_blank x (A \ D)) disjoint_sdiff
  rw [union_sdiff_of_subset hD] at hh
  exact hh

def band2 (z : E → ℂ) : Prop := ∀ e, |(z e).re| ≤ 2

def signField (j : Freq E) : E → ℂ := fun e => if j e < 0 then -2 else 2

omit [DecidableEq E] [Fintype E] in
theorem sign_band (j : Freq E) (t : E → ℝ) : band2 (signField j + irot t) := by
  intro e
  simp only [Pi.add_apply,signField,irot]
  split <;> norm_num

theorem price_phase (A : Finset E) (j : Freq E) :
    (phase (cut A j) (signField j)).re = ∑ e ∈ A, 2 * |(j e:ℝ)| := by
  rw [phase,Complex.re_sum,← sum_subset (subset_univ A) (fun e _ h => by simp [cut,h])]
  refine sum_congr rfl fun e he => ?_
  by_cases h : j e < 0
  · simp [signField,h,cut,he,abs_of_neg (show (j e:ℝ) < 0 by exact_mod_cast h)]
  simp [signField,h,cut,he,abs_of_nonneg (show 0 ≤ (j e:ℝ) by exact_mod_cast not_lt.mp h)]

theorem Reads.bound (hf : Reads A F a) (h : ∀ z, band2 z → ‖F z‖ ≤ ε^A.card)
    (j : Freq E) : ‖a j‖ ≤ ∏ e ∈ A, Cable.toll ε (j e) := by
  obtain ⟨b,hb,he⟩ := hf
  have hv := hb.series.estimate (signField j) (cut A j) (fun y => h _ (sign_band j y))
  rw [price_phase,he] at hv
  simp only [Cable.toll,prod_mul_distrib,prod_const,← Real.exp_sum,neg_mul,
    sum_neg_distrib]
  rwa [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]

end Beads
end Plaquette
