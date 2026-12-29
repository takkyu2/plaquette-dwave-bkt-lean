module

public import Plaquette.BlurBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! All local limits retain the same quantitative lower bound, independently of the diagonal convention. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

namespace Blur
variable {k : ℕ} {x : ℝ}

open Far
variable {p : ℝ} {P : ℝ → ℝ} {D : ℕ → ℕ}
variable {K : ∀ i, Grid n (D i) → Grid n (D i) → ℝ}

theorem joint (hn : 2 ≤ n) (hu : n ≤ 3) (hd : Tendsto D atTop atTop)
    (hk : ∀ᶠ i in atTop, Controlled (reset (K i)) P 0)
    (hm : ∀ k, ∀ᶠ i in atTop, Fixed (reset (K i)) k p)
    (hv : ∀ᶠ i in atTop, ∀ x y, |K i x y| ≤ 1) :
    Long (lifted K) p := by
  refine ⟨Far.compact _ (hv.mono fun _ h _ _ => h _ _),?_⟩
  intro φ G hφ hc
  have hd' := hd.comp hφ.tendsto_atTop
  have hl : cluster (D:=D ∘ φ) (fun i => K (φ i)) G := hc
  have hf := reset_cluster hd' hl
  have hs := hφ.tendsto_atTop.eventually hk
  obtain ⟨q,hq,hr,hh⟩ := pointwise le_rfl hd' (P:=P) hs hf
  have he := plateau hn hu hd' hs (fun k => hφ.tendsto_atTop.eventually (hm k)) hf hq (hh 0)
  refine ⟨q,he,hr,fun a => (hh a).congr' ?_⟩
  have hy : ∀ᶠ y in cofinite, a ≠ y := by
    rw [eventually_cofinite]; simp
  exact hy.mono fun y h => ite_eq_right h

end Blur

end Light
end Crystal
end Plaquette
