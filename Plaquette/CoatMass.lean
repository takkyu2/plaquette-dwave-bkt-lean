module

public import Plaquette.CoatCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum all connected edge supports by the flat law and the local incidence estimate. -/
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

theorem edges (n : ℕ) :
    LocalSum 0 univ (seats (n:=n)) (fun _ => leak) (50*leak) := by
  refine ⟨mul_nonneg (by norm_num) leak_pos.le,fun _ _ => leak_pos.le,fun o => ?_⟩
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (bond_count o)) leak_pos.le
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro e h
  obtain ⟨x,hx,ho⟩ := (mem_around.mp h).2
  refine mem_product.mpr ⟨mem_square.mpr ?_,mem_univ _⟩
  rw [reverse_dist]
  exact (chain_dist o x e.1).trans (Nat.add_le_add ho (seats_close hx (head_seat e)))

theorem incidence (e : Bond n) : 4 * ∑ _ ∈ Polymer.hood (near n) univ e, leak ≤ 1 := by
  have he := (edges n).hood (by simp [spanR,side]) (a:=reach 0) (c:=2001)
    (by norm_num [reach,lengthR,spanR]) e ⟨_,head_seat _⟩
  rw [seats_tiles] at he
  norm_num [leak] at he
  norm_num [near,leak]
  linarith only [he]

theorem budget.mass (hf : budget a F) (ha : Big a) (N i : ℕ) (o : Site n) :
    ∑ A ∈ around (pieces n) (region seats) (spanR 0) o, costPart a F N i A ≤ spare := by
  let W := around univ (seats (n:=n)) (spanR 0) o
  have h := flat_law (near n) (D:=univ) (d:=fun _ => leak) (fun _ _ => leak_pos.le)
  rw [← one_mul (∑ _ ∈ _, _)]
  refine le_trans (h.region (r:=fun _ => 1) (fun _ _ => leak_pos.le) (fun x _ => incidence x)
    (subset_univ W) ?_ ?_) ?_
  · intro A hA
    obtain ⟨hl,x,hx,ho⟩ := mem_around.mp hA
    obtain ⟨e,he,hy⟩ := mem_region.mp hx
    exact ⟨subset_univ _,(mem_zones.mp hl).2,e,mem_around.mpr ⟨mem_univ e,x,hy,ho⟩,he⟩
  · intro A hA
    simp only [one_mul,prod_const,Polymer.flat]
    exact hf.part ha N i (mem_zones.mp (mem_around.mp hA).1).2.1
  exact (mul_le_mul_of_nonneg_left ((edges n).bound o) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num [spare,leak])

end Coat

end Seed
end Plaquette
