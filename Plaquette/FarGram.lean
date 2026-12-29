module

public import Plaquette.FarShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A reflected Cauchy inequality and a direction-independent bound for point differences. -/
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

variable {X : Type} [Fintype X] [DecidableEq X]
structure Gram (K : X → X → ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  one : ∀ x, K x x = 1
  pos : ∀ w, 0 ≤ formOf K w

variable {K : X → X → ℝ} (h : Gram K)
include h
theorem Gram.entry (x y : X) : cov (formOf K) (atomAt x) (atomAt y) = K x y := by
  rw [points,h.symm y x]; ring

theorem Gram.cap (x y : X) : |K x y| ≤ 1 := by
  have hm := h.pos (atomAt x - atomAt y)
  have hp := h.pos (atomAt x + atomAt y)
  rw [(reg K).minus,h.entry,at_point,at_point,h.one,h.one] at hm
  rw [(reg K).plus,h.entry,at_point,at_point,h.one,h.one] at hp
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩

theorem Gram.pair (x y : X) : formOf K (atomAt x - atomAt y) ≤ 4 := by
  rw [(reg K).minus,h.entry,at_point,at_point,h.one,h.one]
  linarith only [(abs_le.mp (h.cap x y)).1]

theorem Gram.gradient (x z y : X) :
    cov (formOf K) (atomAt x - atomAt z) (atomAt y) = K x y - K z y := by
  rw [eq_sub_iff_add_eq,← h.entry z,← (reg K).add,sub_add_cancel,h.entry]

omit h
variable {Q : Profile n d → ℝ} {f p g q : Profile n d} {a : Fin n} {b : Cycle d}

theorem scaling (hp : Opposed a b g q) (r : ℝ) : Opposed a b (r • g) (r • q) := by
  change r • (g ∘ _) = r • (q ∘ _) ∧ r • (g ∘ _) = 0 ∧ r • (q ∘ _) = 0
  rw [hp.1,hp.2.1,hp.2.2,smul_zero]; exact ⟨rfl,rfl,rfl⟩

theorem reflected_bound (hr : Reflections Q) (hf : Opposed a b f p) (hg : Opposed a b g q)
    (ht : cov Q g q ≤ 1) : cov Q f q ^ 2 ≤ cov Q f p := by
  let t := -cov Q f q
  have hh := hr.pos _ _ _ _ (hf.plus (scaling hg t))
  rw [hr.both,hr.symm f (t • q),hr.scale,hr.symm q f,hr.scale,
    hr.rotate hg.exchange hf.exchange.swap,hr.symm q f,hr.scale,hr.symm g (t • q),
    hr.scale,hr.symm q g] at hh
  have he := mul_le_mul_of_nonneg_left ht (sq_nonneg t)
  unfold t at hh he
  linarith only [hh,he]

theorem reverse_bound (hr : Reflections Q) (hf : Opposed a b p f) (hg : Opposed a b q g)
    (ht : cov Q g q ≤ 1) : cov Q f q ^ 2 ≤ cov Q f p := by
  rw [hr.rotate hf.exchange.swap hg.exchange,hr.symm f p]
  exact reflected_bound hr hf hg ((hr.symm q g).le.trans ht)

end Far
end Crystal
end Plaquette
