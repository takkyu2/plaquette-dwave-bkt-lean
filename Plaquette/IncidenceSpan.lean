module

public import Plaquette.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An old local bound on a ball whose radius is a specified multiple of the old scale. -/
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


theorem LocalSum.radius (g : LocalSum j D X₀ m M) (hr : spanR j ≤ side n)
    {c : ℝ} (ha : (a:ℝ) ≤ c*lengthR j) (o : Site n) :
    ∑ x ∈ around D X₀ a o, m x ≤ (2*c+3)^2 * M := by
  have he (x : α) (hx : x ∈ around D X₀ a o) :
      ∃ y ∈ X₀ x, square y (spanR j) ⊆ square o (a+spanR j) := by
    obtain ⟨y,hy,ho⟩ := (mem_around.mp hx).2
    refine ⟨y,hy,fun z hz => mem_square.mpr ?_⟩
    rw [reverse_dist]
    exact (chain_dist o y z).trans (Nat.add_le_add ho
      (by rw [reverse_dist]; exact mem_square.mp hz))
  have ht := g.count hr (filter_subset ..) he
  have hp := lengthR_pos j
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  refine ht.trans ?_
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ g.base
  refine (square_upper ..).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [Nat.cast_add]
  unfold lengthR at *
  linarith only [ha,show 1 ≤ (spanR j:ℝ) from one_length j]

theorem LocalSum.hood (g : LocalSum j D X₀ m M) (hr : spanR j ≤ side n)
    {c : ℝ} (ha : (a:ℝ)+lengthR j ≤ c*lengthR j) (x : α) (hx : (X₀ x).Nonempty) :
    ∑ y ∈ Polymer.hood (graph a X₀) D x, m y ≤ (tiles j (X₀ x):ℝ)*(2*c+3)^2*M := by
  refine le_trans (b:=∑ o ∈ centers j (X₀ x), ∑ y ∈ around D X₀ (a+spanR j) o, m y) ?_ ?_
  · refine cover_sum (fun _ _ _ hy => g.nonneg _ (mem_around.mp hy).1) ?_
    intro y hy
    obtain ⟨hy,ht⟩ := mem_hood.mp hy
    obtain ⟨u,hu,v,hv,he⟩ := (band_edge hx).mp ht
    obtain ⟨o,ho,hm⟩ := tiles_centers j hu
    exact ⟨o,ho,mem_around.mpr ⟨hy,v,hv,(chain_dist o u v).trans
      (by rw [reverse_dist o u]; omega)⟩⟩
  rw [tiles,mul_assoc,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun o _ => g.radius hr (by rw [Nat.cast_add]; exact ha) o

def crowd (b : ℝ) := (4000*b+5)^2

theorem LocalSum.reach (g : LocalSum j D X₀ m M) (z : Zoom n j k b) (x : α)
    (hx : (X₀ x).Nonempty) :
    ∑ y ∈ Polymer.hood (graph (Coarse.reach k) X₀) D x, m y ≤
      (tiles j (X₀ x):ℝ)*crowd b*M := by
  have hh : spanR j ≤ side n := (span_mono z.scale_lt.le).trans z.fits
  have he : (Coarse.reach k:ℝ)+lengthR j ≤ (2000*b+1)*lengthR j := by
    rw [Coarse.reach,Nat.cast_mul,show (spanR k:ℝ) = b * lengthR j from z.step]
    norm_num; exact le_of_eq (by ring)
  exact (g.hood hh he x hx).trans_eq (by unfold crowd; ring)

end Coarse
end Plaquette
