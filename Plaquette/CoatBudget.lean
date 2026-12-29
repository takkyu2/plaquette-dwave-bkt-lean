module

public import Plaquette.CoatMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single numerical budget on marked-bond errors suffices at all subsequent truncations. -/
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

open Coarse.Background

theorem budget.kit_bound (hf : budget a F) (ha : Big a) (N i : ℕ) :
    (kit n N (Theta.breadth i)).Budget a (store F (inverse a i)) := by
  set M := Theta.breadth i
  refine ⟨by unfold spare; positivity,fun r _ => ?_,fun o => ?_⟩
  · have := ramp_large ha
    unfold Circuit.tax;positivity
  have hh : ∀ r ∈ around (tiles n N M) shell (spanR 0) o,
      r.1 ∈ around (pieces n) (region seats) (spanR 0) o :=
    fun r hr => mem_around.mpr ⟨(mem_tiles.mp (mem_around.mp hr).1).1,(mem_around.mp hr).2⟩
  change ∑ r ∈ around (tiles n N M) shell (spanR 0) o,
    (kit n N M).tax a (store F (inverse a i)) r ≤ _
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hh]
  refine le_trans (sum_le_sum fun A hA => ?_) (hf.mass ha N i o)
  have he : ((around (tiles n N M) shell (spanR 0) o).filter fun r => r.1 = A) =
      (tiles n N M).filter (fun r => r.1 = A) := by
    ext r
    rw [mem_filter,mem_around,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [shell,h.2]; exact (mem_around.mp hA).2⟩,h.2⟩⟩
  rw [he,tiles_sum N M _ (mem_around.mp hA).1]
  exact le_rfl

def Common (x y : Site n) (F H : Errors n) :=
  ∀ A ∈ pieces n, Far reachFactor (region seats A) (faultsOf x y) →
    ∀ u, On A u → H A u = F A u

theorem Common.agrees (h : Common x y F H) (N M : ℕ) (G : ℤ → ℝ) (w : Winding) :
    (kit n N M).Agrees (wireData x y w) (store F G) (store H G) := by
  intro r hr hg
  obtain ⟨ha,hu,_⟩ := mem_tiles.mp hr
  have he : Far reachFactor (region seats r.1) (faultsOf x y) := by
    simpa only [remote,wireData,kit,shell,spanR,pow_zero,mul_one] using hg
  rw [store,h _ ha he _ (mem_box.mp hu).1];rfl

end Coat

end Seed
end Plaquette
