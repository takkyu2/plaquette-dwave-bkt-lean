module

public import Plaquette.CablePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Spatial and charge symmetries pass through the Gaussian finite differences, even with the shifted dual anchor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Cable
open Beads Harmonic Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Part n} {u v : Current n}

open Polymer Coarse Coarse.Background Seed.Pool Height
variable {σ : Picture n} {x₀ y₀ : Site n}

def Rigid (F : Errors n) (σ : Picture n) :=
  ∀ (A : Part n) (u : Current n), On A u → F (carry σ A) (rotate σ u) = F A u

def Symmetric (F : Errors n) :=
  (∀ o, Rigid F (frameOnly (Coarse.relocate o))) ∧ Rigid F (frameOnly (exchange n)) ∧
    Rigid F (frameOnly (reverseX n)) ∧ Rigid F (reverseAll n)

def Agrees (x y : Site n) (F H : Errors n) :=
  ∀ A, Far reachFactor (region Seed.seats A) (faultsOf x y) →
    ∀ u, On A u → H A u = F A u

theorem rotate_cut (σ : Picture n) (u : Current n) (A : Part n) :
    cut (carry σ A) (rotate σ u) = rotate σ (cut A u) := by
  funext e
  obtain ⟨f,rfl⟩ := (onBond σ).surjective e
  by_cases h : f ∈ A <;> simp [cut,carry,rotate_at,h,Coarse.signed]

theorem pairBase_rotate (σ : Picture n) (a : ℝ) (u : Current n) (e : Bond n) :
    pairBase a (rotate σ u (onBond σ e)) = pairBase a (u e) := by
  cases h : direction σ e.2 <;> simp [rotate_at,h,Coarse.signed,Circle.base_even]

theorem carry_diff (σ : Picture n) (A D : Part n) :
    carry σ A \ carry σ D = carry σ (A \ D) := (map_sdiff ..).symm
theorem carry_card (σ : Picture n) (A : Part n) :
    (carry σ A).card = A.card := card_map _

theorem Rigid.coat_fix (h : Rigid F σ) (a : ℝ) : FixedBy (coat a F) σ := by
  intro A _ u _
  have he : (carry σ A).powerset = (carry σ).finsetCongr A.powerset := pass_set _ _
  rw [coat,he,pass_sum,coat]
  refine sum_congr rfl fun D _ => ?_
  rw [carry_card,carry_card,rotate_cut,h _ _ (cut_on D u),carry_diff]
  simp only [carry,pass_prod,pairBase_rotate]

theorem Symmetric.coat_symm (h : Symmetric F) (a : ℝ) : Symm (coat a F) :=
  ⟨fun o => (h.1 o).coat_fix _,h.2.1.coat_fix _,h.2.2.1.coat_fix _,h.2.2.2.coat_fix _⟩

theorem Agrees.coat_common (h : Agrees x₀ y₀ F H) (a : ℝ) : Common x₀ y₀ (coat a F) (coat a H) := by
  intro A _ hf u _
  refine sum_congr rfl fun D hd => ?_
  have hh : Far reachFactor (region Seed.seats D) (faultsOf x₀ y₀) := by
    intro x hx
    obtain ⟨e,he,he'⟩ := mem_region.mp hx
    exact hf x (mem_region.mpr ⟨e,mem_powerset.mp hd he,he'⟩)
  rw [h _ hh _ (cut_on D u)]

end Cable
end Plaquette
