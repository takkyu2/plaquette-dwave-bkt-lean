module

public import Plaquette.FarPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Off-diagonal limits of reflection-positive probes. A diagonal reset leaves the reflection inequality unchanged. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {a : Fin n} {b : Cycle d} {f v : Profile n d}
variable {G K : Grid n d → Grid n d → ℝ} {P : ℝ → ℝ}

theorem exchange_sq (h : Exchange a b f v) :
    ∑ x, (f x)^2 = ∑ x, (v x)^2 := by
  rw [divide_cells a b (fun x => (f x)^2),divide_cells a b (fun x => (v x)^2)]
  refine sum_congr rfl fun i _ => ?_
  change (f ∘ cells a b false) i ^ 2 + (f ∘ cells a b true) i ^ 2 = _
  rw [h.1,h.2,add_comm]; rfl

theorem disjoint_sq (h : Opposed a b f v) :
    ∑ x, ((f+v) x)^2 = ∑ x, ((f-v) x)^2 := by
  rw [divide_cells a b (fun x => ((f+v) x)^2),divide_cells a b (fun x => ((f-v) x)^2)]
  refine sum_congr rfl fun i _ => ?_
  have he : f (cells a b true i) = 0 := congrFun h.2.1 i
  have hh : v (cells a b false i) = 0 := congrFun h.2.2 i
  simp [he,hh]

theorem reset_mirror (h : Reflections (formOf K)) : Reflections (formOf (reset K)) := by
  refine ⟨reg _,?_,?_⟩
  · intro a b f v he
    rw [reset_value h,reset_value h,h.turn _ _ _ _ he,exchange_sq he]
  intro a b f v he
  have hh := h.pos _ _ _ _ he
  rw [cov] at hh ⊢
  rw [reset_value h,reset_value h,disjoint_sq he,add_sub_add_right_eq_sub]
  exact hh

structure Short (G : Grid n d → Grid n d → ℝ) (P : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 < t → 0 ≤ P t
  close : ∀ t, 0 < t → ∃ Q, Reflections Q ∧
    (∀ f, |Q f - formOf G f| ≤ Time.mass f ^ 2 * t) ∧
    ∀ f, Q (lap f) ≤ P t * (dir f f + ∑ x, (lap f x)^2)

theorem probe {c A t : ℝ} (hr : Reflections (formOf K))
    (hi : Dominated (formOf K) c) (ha : ∀ x y, |K x y| ≤ A)
    (hd : ∀ x, G x x = 1) (ht : 0 < t) (he : ∀ x y, x ≠ y → |K x y - G x y| ≤ t) :
    (∀ f, |formOf (reset K) f - formOf G f| ≤ Time.mass f ^ 2 * t) ∧
    ∀ f, formOf (reset K) (lap f) ≤ (|c|+A+1)*(dir f f + ∑ x, (lap f x)^2) := by
  constructor
  · intro f; apply combine_uniform _ f
    intro x y
    by_cases hxy : x = y
    · subst y; simpa [reset,hd] using ht.le
    rw [reset,ite_eq_right hxy]; exact he x y hxy
  intro f
  rw [reset_value hr,mul_add (|c|+A+1)]
  have hl := ha 0 0
  refine add_le_add ((hi f).trans (mul_le_mul_of_nonneg_right ?_ (dir_nonneg f)))
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  · linarith only [le_abs_self c,hl,abs_nonneg (K 0 0)]
  linarith only [abs_nonneg c,(abs_le.mp hl).1]

theorem limiting {x y u : ℝ} (h : ∀ t, 0 < t → x ≤ y + u*t) : x ≤ y := by
  have hf : Tendsto (fun t : ℝ => y + u*t) (𝓝[>] 0) (𝓝 y) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h₀.const_mul u).const_add y
  apply ge_of_tendsto hf
  exact eventually_mem_nhdsWithin.mono fun _ ht => h _ ht

theorem Short.mirror (h : Short G P) : Reflections (formOf G) := by
  have he (f v : Profile n d) (ht : ∀ Q, Reflections Q → Q f ≤ Q v) :
      formOf G f ≤ formOf G v := by
    apply limiting (u:=Time.mass f^2+Time.mass v^2)
    intro t hp
    obtain ⟨Q,hr,hc,_⟩ := h.close t hp
    linarith only [(abs_le.mp (hc f)).1,(abs_le.mp (hc v)).2,ht Q hr]
  refine ⟨reg _,?_,?_⟩
  · intro a b f v hx
    exact le_antisymm (he f v fun _ hr => (hr.turn _ _ _ _ hx).le)
      (he v f fun _ hr => (hr.turn _ _ _ _ hx).ge)
  intro a b f v hx
  apply div_nonneg (sub_nonneg.mpr (he _ _ ?_)) (by norm_num)
  intro Q hr
  have hp := hr.pos a b f v hx
  rw [cov] at hp
  linarith only [hp]

end Far
end Crystal
end Plaquette
