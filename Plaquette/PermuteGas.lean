module

public import Plaquette.PermuteZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Term, partition ratio and its subset differences transform over the same coefficient map. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {σ : Equiv.Perm α} {G H : Contact α} {A B D E : Finset α} {x y : α}
    {R : Type} [CommRing R] {τ : R →+* R} {u : α → R}
    {ε : ℂ →+* ℂ} {w : α → ℂ}


variable [DecidableEq α] (g : Preserves σ G)

include g

theorem Preserves.solo (A : Finset α) :
    Polymer.solo G (σ.finsetCongr A) = σ.finsetCongr (Polymer.solo G A) := by
  ext y
  obtain ⟨x,rfl⟩ := σ.surjective y
  unfold Preserves at g
  simp only [pass_mem,mem_solo,pass_all,g,σ.injective.eq_iff]

theorem Preserves.rest (A : Finset α) :
    Polymer.rest G (σ.finsetCongr A) = σ.finsetCongr (Polymer.rest G A) := by
  rw [Polymer.rest,Polymer.rest,g.solo]
  exact (map_sdiff A _).symm

omit [DecidableEq α] in
theorem Preserves.fringe (A D : Finset α) :
    Polymer.fringe G (σ.finsetCongr D) (σ.finsetCongr A) = σ.finsetCongr (Polymer.fringe G D A) := by
  ext y
  obtain ⟨x,rfl⟩ := σ.surjective y
  unfold Preserves at g
  simp only [pass_mem,mem_fringe,pass_some,g]

omit [DecidableEq α] in
theorem Preserves.term (hu : ∀ x ∈ A, u (σ x) = τ (u x)) :
    Polymer.term G u (σ.finsetCongr A) = τ (Polymer.term G u A) := by
  simp only [Polymer.term,g.fits,pass_prod,apply_ite τ,map_zero,map_prod]
  exact if_congr Iff.rfl (prod_congr rfl hu) rfl

omit [DecidableEq α] in
theorem Preserves.gas (hu : ∀ x ∈ A, u (σ x) = τ (u x)) :
    Polymer.gas G u (σ.finsetCongr A) = τ (Polymer.gas G u A) := by
  rw [Polymer.gas,Polymer.gas,pass_set,pass_sum,map_sum]
  exact sum_congr rfl fun _ hx => g.term fun _ h => hu _ (mem_powerset.mp hx h)

theorem Preserves.piece (hu : ∀ x ∈ A, w (σ x) = ε (w x)) (B : Finset α) :
    Polymer.piece G w (σ.finsetCongr B) (σ.finsetCongr A) = ε (Polymer.piece G w B A) := by
  rw [Polymer.piece,Polymer.piece,mob,mob,pass_set,pass_sum,map_sum]
  refine sum_congr rfl fun C hc => ?_
  have hh := fun x hx => hu x (mem_powerset.mp hc hx)
  rw [map_mul,map_pow,map_neg,map_one,quotGas,quotGas,map_div₀,← show
    σ.finsetCongr (C\B) = σ.finsetCongr C \ σ.finsetCongr B from map_sdiff ..,
    g.gas (τ:=ε) (A:=C\B) (u:=w) (fun x hx => hh x (sdiff_subset hx)),g.gas hh]
  simp

end Polymer
end Plaquette
