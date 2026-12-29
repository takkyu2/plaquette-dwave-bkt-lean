module

public import Plaquette.ThinCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The deletion condition needs a uniform budget only at labels carrying a nonzero scalar. -/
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


def small (j : ℕ) (L : α → Label n) (x : α) := tiles j (L x) ≤ 1

def edgeGas (j k : ℕ) (L : α → Label n) := thin (mid k L) (small j L)

theorem crowd_one (hb : 0 ≤ b) : 1 ≤ crowd b :=
  one_le_pow₀ (by linarith)

theorem LocalSum.point (g : LocalSum j D X₀ m M) (hx : x ∈ D) (he : (X₀ x).Nonempty) :
    m x ≤ M := by
  obtain ⟨o,ho⟩ := he
  exact le_trans (single_le_sum (f:=m)
    (fun _ hy => g.nonneg _ (mem_around.mp hy).1)
    (mem_around.mpr ⟨hx,o,ho,by simp [R_zero]⟩)) (g.bound o)

theorem LocalSum.sparse (g : LocalSum j D X₀ m M) (z : Zoom n j k b)
    (hu : ∀ x ∈ D, (X₀ x).Nonempty) (hM : crowd b * M ≤ 1/16) :
    Sparse (edgeGas j k X₀) m D := by
  refine ⟨g.nonneg,fun x hx => ?_⟩
  by_cases hs : small j X₀ x
  · have he : Polymer.hood (edgeGas j k X₀) D x ⊆ Polymer.hood (graph (Coarse.reach k) X₀) D x := by
      intro y hy
      obtain ⟨hy,h⟩ := mem_hood.mp hy
      exact mem_hood.mpr ⟨hy,hit_le (thin_edge h) (reach_apart k)⟩
    refine (sum_le_sum_of_subset_of_nonneg he (fun _ hy _ =>
      g.nonneg _ (mem_hood.mp hy).1)).trans ((g.reach z x (hu x hx)).trans ?_)
    have he : (tiles j (X₀ x):ℝ) ≤ 1 := by exact_mod_cast (show tiles j (X₀ x) ≤ 1 from hs)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (by unfold crowd; positivity) g.base) he).trans hM
  have he : Polymer.hood (edgeGas j k X₀) D x = {x} := by
    ext y
    rw [mem_hood,mem_singleton]
    exact ⟨fun h => (h.2.resolve_right (fun e => hs e.1)).symm,fun e => by
      rw [e]; exact ⟨hx,(edgeGas j k X₀).self _⟩⟩
  rw [he,sum_singleton]
  exact (g.point hx (hu x hx)).trans
    ((le_mul_of_one_le_left g.base (crowd_one z.pos.le)).trans hM)

theorem hit_moved (hu : Y₀ x ⊆ X₀ x) (hv : Y₀ y ⊆ X₀ y) (hx : (Y₀ x).Nonempty)
    (he : (graph d Y₀).hit x y) : (graph d X₀).hit x y :=
  Or.inr (fun hf => ((band_iff hx).mp he) (far_sub hf hu hv))

theorem LocalSum.contacts (g : LocalSum j D X₀ m M) (z : Zoom n j k b)
    (hm : ∀ x ∈ D, Move j (X₀ x) (Y₀ x)) (hM : crowd b * M ≤ 1/16) :
    ∀ x ∈ D, 8*∑ y ∈ Polymer.hood (graph (Coarse.reach k) Y₀) D x, m y ≤ (tiles j (X₀ x):ℝ) := by
  intro x hx
  have hi := hm x hx
  have he : Polymer.hood (graph (Coarse.reach k) Y₀) D x ⊆ Polymer.hood (graph (Coarse.reach k) X₀) D x := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_hood.mp hy
    exact mem_hood.mpr ⟨hy,hit_moved hi.sub (hm _ hy).sub hi.live h⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=m) he
    (fun _ hy _ => g.nonneg _ (mem_hood.mp hy).1)).trans (g.reach z x (hi.live.mono hi.sub))
  linarith only [hh,mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α:=ℝ) (tiles j (X₀ x))),
    (Nat.cast_nonneg (α:=ℝ) (tiles j (X₀ x)))]

end Coarse
end Plaquette
