module

public import Plaquette.SprigFinish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite tests suffice to control the determinant of four complete source ratios. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}


structure Cut (t ε : ℝ) (K : ℕ) : Prop where
  pos : 0 < ε
  bound : ε ≤ 1/100
  total : 44*Real.exp 4*ε ≤ t
  tail : ∀ i ≥ K, 16*(1/2:ℝ)^i ≤ ε*(3/4:ℝ)^i

theorem enough_scales (ht : 0 < t) : ∃ ε K, Cut t ε K := by
  let ε := min (t/(44*Real.exp 4)) (1/100)
  have hp : 0 < ε := by unfold ε;positivity
  obtain ⟨K,hK⟩ := finite_cut hp
  refine ⟨ε,K,hp,min_le_right ..,?_,hK⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_left ..)

variable {K : ℕ} {D₀ : Bool → Bool → Background n} {G₀ : Bool → Bool → Batch n}

theorem finite (hc : Cut t ε K) (he : E ≤ ε)
    (w : Program q h B r A M b ρ T U J P₀ l₀ u₀ m)
    (a₀ : Selected q h r T U J P₀ l₀ u₀ m x₀)
    (d₀ : ∀ a c, Pairing (D₀ a c) (q x₀) h B r M b T U W V C₀ C J m (P₀ x₀) (G₀ a c))
    (hu : ends n (J m) m U E) (hv : ends n (J m) m V E)
    (g : ∀ a b, evolve (D₀ a b) (q x₀) h (times J) (roots J P₀ x₀) (G₀ a b) (m+1))
    (h₁ : ∀ i < K, i < m+1 → ‖Canopy.cycle (fun a b =>
      factor (D₀ a b) (q x₀) h (times J) (roots J P₀ x₀) (G₀ a b) i)‖ ≤ ε*(3/4:ℝ)^i) :
    ‖Canopy.cycle (fun a b => read 0 (G₀ a b) / read 0 (P₀ x₀))‖ ≤ t := by
  have hl : E ≤ 1 := he.trans (hc.bound.trans (by norm_num))
  obtain ⟨_,z,hz,hp⟩ := w.clear a₀ hu hl
  let f (a b : Bool) := factor (D₀ a b) (q x₀) h (times J) (roots J P₀ x₀) (G₀ a b)
  let y (a b : Bool) := finalValue (D₀ a b) (q x₀) h (times J) (roots J P₀ x₀) (G₀ a b) (m+1)
  have hs (a b : Bool) (i : ℕ) (hi : i < m+1) : small i (f a b i) := (g a b i hi).log
  have eq (a b : Bool) : read 0 (G₀ a b) / read 0 (P₀ x₀) =
      (∏ i ∈ range (m+1), f a b i)*(y a b/z) := expression (g a b) hp
  simp only [eq]
  refine le_trans (combine hc.pos.le hc.bound he (V:=y)
    (fun a b => remainder w a₀ (d₀ a b) hv hl) hz hs ?_) hc.total
  intro i hi
  rcases lt_or_ge i K with h|h
  · exact h₁ i h hi
  exact (all_small (hs false false i hi) (hs true true i hi) (hs false true i hi)
    (hs true false i hi)).trans (hc.tail i h)

end Sprig
end Coarse
end Plaquette
