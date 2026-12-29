module

public import Plaquette.ThinBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Raising or relocating a local bound, and counting the growth in a change of scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


variable {c : ℝ}

theorem LocalSum.mono (g : LocalSum j D X₀ m M) (he : M ≤ N) : LocalSum j D X₀ m N :=
  ⟨g.base.trans he,g.nonneg,fun o => (g.bound o).trans he⟩

theorem LocalSum.lower (g : LocalSum j D X₀ m M) (hv : ∀ x ∈ D, 0 ≤ v x)
    (he : ∀ x ∈ D, v x ≤ m x) : LocalSum j D X₀ v M :=
  ⟨g.base,hv,fun o => (sum_le_sum (fun _ h => he _ (mem_around.mp h).1)).trans (g.bound o)⟩

theorem LocalSum.scale (g : LocalSum j D X₀ m M) (hc : 0 ≤ c) :
    LocalSum j D X₀ (fun x => c * m x) (c*M) := by
  refine ⟨mul_nonneg hc g.base,fun _ hx => mul_nonneg hc (g.nonneg _ hx),fun o => ?_⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (g.bound o) hc

theorem LocalSum.add (g : LocalSum j D X₀ m M) (h : LocalSum j D X₀ v N) :
    LocalSum j D X₀ (m+v) (M+N) := by
  refine ⟨add_nonneg g.base h.base,fun _ hx => add_nonneg (g.nonneg _ hx) (h.nonneg _ hx),fun o => ?_⟩
  simp only [Pi.add_apply,sum_add_distrib]
  exact add_le_add (g.bound o) (h.bound o)

theorem LocalSum.move (g : LocalSum j D X₀ m M) (he : ∀ x ∈ D, Y₀ x ⊆ X₀ x) :
    LocalSum j D Y₀ m M := by
  refine ⟨g.base,g.nonneg,fun o => le_trans ?_ (g.bound o)⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hx _ => g.nonneg _ (mem_around.mp hx).1)
  intro x hx
  obtain ⟨hx,hh⟩ := mem_around.mp hx
  exact mem_around.mpr ⟨hx,hh.mono le_rfl (he _ hx)⟩

def grow (b : ℝ) := (2*b+3)^2

theorem LocalSum.zoom (g : LocalSum j D X₀ m M) (z : Zoom n j k b) :
    LocalSum k D X₀ m (grow b*M) := by
  refine ⟨mul_nonneg (sq_nonneg _) g.base,g.nonneg,fun o => ?_⟩
  exact g.radius ((span_mono z.scale_lt.le).trans z.fits) z.step.le o

def paidRate (j : ℕ) (r : ℝ) (L : α → Label n) (m : α → ℝ) :=
  fun x => charge j r (L x) * m x

def inflate (j : ℕ) (r t : ℝ) (L : α → Label n) (m : α → ℝ) :=
  fun x => (3*r*t) * paidRate j r L m x

theorem charge_pos {r : ℝ} (hr : 1 ≤ r) (j : ℕ) (X : Label n) : 0 < charge j r X :=
  zero_lt_one.trans_le (charge_one _ _ hr)

end Coarse
end Plaquette
