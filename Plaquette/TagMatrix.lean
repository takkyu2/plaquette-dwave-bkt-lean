module

public import Plaquette.CutTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Closed formula for a single block with two active labels, even when other tags are held fixed. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


def block (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) :=
  integrate (driving H o F) (origin κ ι)

theorem block_zero {F : ι → Sq κ} (H : Sq κ) (o : ι → ℕ) {s : Fock ι}
    {i : ι} (hi : i ∈ s) (he : F i = 0) : block H o F s = 0 := by
  let r : ι → ℝ := fun j => if j = i then 0 else 1
  let a := AlgHom.id ℝ (Sq κ)
  have hf : ∀ j, F j = r j • a (F j) := by
    intro j
    by_cases hj : j=i
    · subst j; simp [he]
    · simp [a,r,hj]
  have hh := exp_range _ _ (route a r) (LinearMap.continuous_of_finiteDimensional _)
    (route_drive a r o (show H = a H from rfl) hf) (origin κ ι)
  have ho : route a r (origin κ ι) = origin κ ι := by
    funext t
    by_cases ht : t = ∅
    · subst t; simp [route_eq,origin]
    · simp [route_eq,origin,ht]
  rw [ho] at hh
  have ht := congrFun hh s
  have hz : ∏ j ∈ s, r j = 0 := prod_eq_zero hi (by simp [r])
  rw [route_eq,hz,zero_smul] at ht
  exact ht.symm

def twoHeat (H : Sq κ) (F : Bool → Sq κ) := block H Bool.toNat F univ

variable {o : ι → ℕ} {e : Bool ↪ ι} {r : Fock ι} (h : Fits o e r)
include h

theorem Fits.read (H : Sq κ) (F : ι → Sq κ) (G : Bool → Sq κ) (Y : Table κ ι)
    (he : ∀ i, F (e i) = G i) (hr : ∀ j ∈ r, F j = 0)
    (hy : ∀ t, t ≠ ∅ → Y (prefixTags e r t) = 0) :
    integrate (driving H o F) Y (prefixTags e r univ) = twoHeat H G * Y r := by
  have hh : cutout κ (prefixTags e r) Y = rightEnd (Y r) (origin κ Bool) := by
    funext s
    rw [cutout_apply,rightEnd_apply,origin]
    split
    · next hs => subst s; simp [prefixTags]
    · next hs => rw [hy _ hs,zero_mul]
  have hc := h.evolve H F G Y he hr
  rw [hh,rightEnd_flow] at hc
  exact congrFun hc univ

theorem Fits.block (H : Sq κ) (F : ι → Sq κ) (G : Bool → Sq κ)
    (he : ∀ i, F (e i) = G i) (hr : r = ∅) (B : Sq κ) :
    integrate (driving H o F) (rightEnd B (origin κ ι)) (prefixTags e r univ) =
      twoHeat H G * B := by
  subst r
  rw [h.read _ _ G _ he (by simp),rightEnd_apply,origin,ite_eq_left rfl,one_mul]
  intro t ht; simp [rightEnd_apply,origin,prefixTags,ht]

end Surface
end Plaquette
