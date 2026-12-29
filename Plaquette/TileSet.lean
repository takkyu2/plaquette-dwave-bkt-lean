module

public import Plaquette.Paint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Each connected marked set carries two integer arrays, the physical error and one inverse shift per marked edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

def tiles (n N M : ℕ) : Finset (Tile n) :=
  (pieces n ×ˢ (grid (Bond n) N ×ˢ grid (Bond n) M)) |>.filter (fun r => On r.1 r.2.1 ∧ On r.1 r.2.2)

@[simp] theorem mem_tiles {r : Tile n} :
    r ∈ tiles n N M ↔ r.1 ∈ pieces n ∧ r.2.1 ∈ box r.1 N ∧ r.2.2 ∈ box r.1 M := by
  rw [tiles,mem_filter,mem_product,mem_product,mem_grid,mem_grid,mem_box,mem_box]
  exact ⟨fun h => ⟨h.1.1,⟨h.2.1,h.1.2.1⟩,h.2.2,h.1.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1.2,h.2.2.2⟩,h.2.1.1,h.2.2.1⟩⟩

theorem tiles_sum {R : Type} [AddCommMonoid R] (N M : ℕ) (f : Tile n → R)
    (ha : A ∈ pieces n) :
    (∑ r ∈ tiles n N M with r.1 = A, f r) = ∑ u ∈ box A N, ∑ v ∈ box A M, f (A,u,v) := by
  symm
  rw [← sum_product']
  refine sum_bij' (fun p _ => (A,p)) (fun r _ => r.2)
    (fun _ h => mem_filter.mpr ⟨mem_tiles.mpr ⟨ha,mem_product.mp h⟩,rfl⟩)
    ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  · intro r h
    rw [← (mem_filter.mp h).2]
    exact mem_product.mpr (mem_tiles.mp (mem_filter.mp h).1).2
  exact fun _ h => Prod.ext (mem_filter.mp h).2.symm rfl

def kit (n N M : ℕ) : Circuit n (Tile n) where
  gate := graph (reach 0) shell
  list := tiles n N M
  site := shell
  wire i := realJ (load i)

theorem localized (n N M : ℕ) : (kit n N M).Localized := by
  refine ⟨fun r hr => ?_,fun r hr => ?_,fun _ _ _ _ => id⟩
  · exact mem_labels.mpr (link_region (fun x _ => mem_labels.mp (seats_label x))
      (mem_zones.mp (mem_tiles.mp hr).1).2)
  intro i x hx
  obtain ⟨_,hu,hv⟩ := mem_tiles.mp hr
  have he : (x,i) ∈ r.1 := by
    by_contra hn
    exact hx (by simp [kit,realJ,load,(mem_box.mp hu).1 _ hn,(mem_box.mp hv).1 _ hn])
  exact ⟨x,into_region seats he (head_seat (x,i)),by simp [R_zero]⟩

end Coat

end Seed
end Plaquette
