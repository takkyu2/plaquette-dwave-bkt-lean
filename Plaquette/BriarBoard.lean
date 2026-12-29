module

public import Plaquette.BriarPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! A common patch and a lower bound for the distances control a single determinant. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Briar
open Harmonic Canopy Background Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}

variable {R L K : ℕ} {δ : ℝ} {x₀' y₀' : Bool → Site n} {w : Bool → Bool → Winding} {G₀ : Bool → Bool → Batch n}


variable {l : ℕ} {X₀ Y₀ : Bool → Site n}

theorem one_cross (gs : Square s h ε X₀ Y₀ w G₀ R) (hp : distant R X₀ Y₀)
    (g : ∀ a b, evolve (board X₀ Y₀ w a b) s h J p (G₀ a b) m)
    (hz : J 0 = 0) (hh : 0 ≤ h) (he : 0 ≤ ε) (hi : i < m)
    (hd : scope J i l ≤ R) :
    ‖Canopy.cycle (fun a b => Sprig.factor (board X₀ Y₀ w a b) s h J p (G₀ a b) i)‖ ≤
      cost J i l ε := by
  let j := J i
  let k := J (i+1)
  let Z (a b : Bool) := stage (board X₀ Y₀ w a b) s h J p (G₀ a b) i
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  have hf : distant (limitDist j k l) X₀ Y₀ := fun a b => hb.trans_lt (hp a b)
  refine Canopy.cross (p:=Z) (q:=rootPlan J p i)
    (g false false i hi).quiet (fun a b => (g a b i hi).stable.quiet)
    (fun a b => centered s h j k (p i) _ (X₀ a) (Y₀ b) (w a b)) ?_ ?_
    (mul_nonneg he (zero_le_one.trans (fee_ge ..))) hf
  · exact fun a => spot (gs.rows a) (g a a) (g a (!a)) hz hh hi ha
  exact fun b => spot (gs.cols b) (g b b) (g (!b) b) hz hh hi ha

open Filter Topology

theorem control (J : ℕ → ℕ) (i : ℕ) (ht : 0 < t) :
    ∃ l : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε ≤ δ → cost J i l ε ≤ t := by
  have h : Tendsto (fun l => cost J i l 0) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 4
    have h₂ := h₁.mul_const (Polymer.Orchard.crossPrice (Canopy.capacity (J i)))
    simpa [cost,Polymer.Orchard.bill,Polymer.Orchard.residual] using h₂
  obtain ⟨l,hl⟩ := (h.eventually (gt_mem_nhds ht)).exists
  have hc : Continuous (cost J i l) := by
    unfold cost Polymer.Orchard.bill Polymer.Orchard.residual
    fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hl))
  refine ⟨l,δ/2,by positivity,fun ε hε he => le_of_lt (hδ ?_)⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hε]
  linarith

end Briar
end Coarse
end Plaquette
