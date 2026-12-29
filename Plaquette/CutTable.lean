module

public import Plaquette.TagCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Reading a smaller subset of external tags and translating a right multiplier through a marked evolution. -/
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


def rightEnd (B : Sq κ) : Table κ ι →ₗ[ℝ] Table κ ι where
  toFun X t := X t * B
  map_add' := by intro X Y; funext s; simp [add_mul]
  map_smul' := by intro r X; funext s; simp

omit [Nonempty κ] [DecidableEq ι] [Fintype ι] in
theorem rightEnd_apply (B : Sq κ) (X : Table κ ι) (s : Fock ι) :
    rightEnd B X s = X s * B := rfl

theorem rightEnd_flow (B H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (X : Table κ ι) :
    integrate (driving H o F) (rightEnd B X) = rightEnd B (integrate (driving H o F) X) := by
  symm
  apply exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
  intro Y
  change rightEnd B (driving H o F Y) = driving H o F (rightEnd B Y)
  funext s
  simp only [rightEnd_apply,drive,add_mul,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_assoc]

def cutout (κ : Type) (k : Fock Bool → Fock ι) : Table κ ι →ₗ[ℝ] Table κ Bool where
  toFun X := X ∘ k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Nonempty κ] [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι] in
theorem cutout_apply (k : Fock Bool → Fock ι) (X : Table κ ι) (s : Fock Bool) :
    cutout κ k X s = X (k s) := rfl

def prefixTags (e : Bool ↪ ι) (r : Fock ι) (s : Fock Bool) := s.map e ∪ r

structure Fits (o : ι → ℕ) (e : Bool ↪ ι) (r : Fock ι) : Prop where
  fresh : ∀ i, e i ∉ r
  sign : ∀ s : Fock Bool, ∀ i ∈ s, signAt o (e i) (prefixTags e r s) = signAt Bool.toNat i s

variable {o : ι → ℕ} {e : Bool ↪ ι} {r : Fock ι} (h : Fits o e r)
include h

omit [Fintype ι] in
theorem Fits.remove (s : Fock Bool) (i : Bool) :
    (prefixTags e r s).erase (e i) = prefixTags e r (s.erase i) := by
  ext j
  by_cases he : j = e i
  · simp [he,prefixTags,h.fresh]
  have hh : (∃ k ∈ s, e k = j) ↔ (∃ k ∈ s.erase i, e k = j) := by
    constructor
    · rintro ⟨k,hk,rfl⟩; exact ⟨k,mem_erase.mpr ⟨mt (congrArg _) he,hk⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩; exact ⟨k,mem_of_mem_erase hk,rfl⟩
  simp only [prefixTags,mem_erase,ne_eq,he,not_false_eq_true,true_and,mem_union,Finset.mem_map]
  simp only [mem_erase,ne_eq] at hh
  exact or_congr hh Iff.rfl

theorem Fits.evolve (H : Sq κ) (F : ι → Sq κ) (G : Bool → Sq κ) (Y : Table κ ι)
    (he : ∀ i, F (e i) = G i) (hr : ∀ j ∈ r, F j = 0) :
    cutout κ (prefixTags e r) (integrate (driving H o F) Y) =
      integrate (driving H Bool.toNat G) (cutout κ (prefixTags e r) Y) := by
  apply exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
  intro X
  change cutout κ (prefixTags e r) (driving H o F X) = driving H Bool.toNat G (cutout κ (prefixTags e r) X)
  funext s
  simp only [cutout_apply,drive]
  congr 1
  have hd : Disjoint (s.map e) r := by
    rw [disjoint_left]
    intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj; exact h.fresh _
  let f := fun j => signAt o j (prefixTags e r s) • (F j * X ((prefixTags e r s).erase j))
  have hx : ∑ j ∈ prefixTags e r s, f j = ∑ i ∈ s, f (e i) := by
    rw [prefixTags,sum_union hd,sum_eq_zero (s := r) (fun j hj => by
      simp only [f,hr j hj,zero_mul,smul_zero]),add_zero,sum_map]
  rw [hx]
  exact sum_congr rfl fun i hi => by dsimp [f]; rw [h.sign s i hi,he,h.remove]

end Surface
end Plaquette
