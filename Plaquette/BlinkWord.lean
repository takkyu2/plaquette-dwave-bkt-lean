module

public import Plaquette.BlinkDefect
public import Plaquette.CAR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The signed exterior product is independent of the order of the four active labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

namespace Blink
open Time Filter Topology Surface
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable {H : Sq κ} {F : Fin 4 → Sq κ} {δ a r : ℝ}

def product (F : Fin 4 → Sq κ) (s : Fock (Fin 4)) : Sq κ :=
  if h : s.Nonempty then
    signAt Fin.val (s.min' h) s • (F (s.min' h) * product F (s.erase (s.min' h)))
  else 1
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (min'_mem _ _)

def Skew (F : Fin 4 → Sq κ) := ∀ i j, i ≠ j → F i * F j = -(F j * F i)

theorem erase_sign (i : Fin 4) (s : Fock (Fin 4)) :
    signAt Fin.val i s = signAt Fin.val i (s.erase i) := by
  unfold signAt
  congr 2
  ext j
  simp only [mem_filter,mem_erase]
  exact ⟨fun h => ⟨⟨fun he => by subst j; exact (lt_irrefl _) h.2,h.1⟩,h.2⟩,
    fun h => ⟨h.1.2,h.2⟩⟩

theorem crossing {i j : Fin 4} {s : Fock (Fin 4)} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    signAt Fin.val i s * signAt Fin.val j (s.erase i) =
    -(signAt Fin.val j s * signAt Fin.val i (s.erase j)) := by
  let t := (s.erase i).erase j
  have h₁ : insert j t = s.erase i := insert_erase (mem_erase.mpr ⟨hne.symm,hj⟩)
  have h₂ : insert i t = s.erase j := by
    unfold t; rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hne,hi⟩)]
  have hh := sign_swap Fin.val Fin.val_injective hne
    (show i ∉ t by simp [t]) (show j ∉ t by simp [t])
  rw [h₁,h₂] at hh
  rw [erase_sign i s,erase_sign j s,erase_sign j (s.erase i),erase_sign i (s.erase j),
    show (s.erase j).erase i = (s.erase i).erase j from erase_right_comm]
  exact hh

omit [Nonempty κ] in
theorem pick (h : Skew F) (s : Fock (Fin 4)) (i : Fin 4) (hi : i ∈ s) :
    product F s = signAt Fin.val i s • (F i * product F (s.erase i)) := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    have hs : s.Nonempty := ⟨i,hi⟩
    let j := s.min' hs
    have hj : j ∈ s := min'_mem _ _
    rw [product,dite_eq_left hs]
    change signAt Fin.val j s • (F j * product F (s.erase j)) = _
    by_cases he : j = i
    · rw [he]
    rw [ih _ (erase_ssubset hj) i (mem_erase.mpr ⟨Ne.symm he,hi⟩),
      ih _ (erase_ssubset hi) j (mem_erase.mpr ⟨he,hj⟩),
      Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,crossing hj hi he,
      show (s.erase i).erase j = (s.erase j).erase i from erase_right_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,h j i he,
      Matrix.neg_mul,neg_smul,smul_neg,neg_neg]

omit [Nonempty κ] in
theorem full (h : Skew F) : product F univ = F 0 * (F 1 * (F 2 * F 3)) := by
  have he : (univ : Fock (Fin 4)) = {0,1,2,3} := by decide
  rw [he,pick h _ 0 (by decide),
    show ({0,1,2,3} : Fock (Fin 4)).erase 0 = {1,2,3} by decide,
    pick h _ 1 (by decide),show ({1,2,3} : Fock (Fin 4)).erase 1 = {2,3} by decide,
    pick h _ 2 (by decide),show ({2,3} : Fock (Fin 4)).erase 2 = {3} by decide,
    pick h _ 3 (by decide),erase_singleton]
  have hs (i : Fin 4) (s : Fock (Fin 4)) (he : ∀ j ∈ s, i ≤ j) : signAt Fin.val i s = 1 := by
    rw [signAt,filter_eq_empty_iff.mpr (fun j hj => not_lt.mpr (show i.val ≤ j.val from he j hj)),card_empty,pow_zero]
  rw [hs 0 _ (by decide),hs 1 _ (by decide),hs 2 _ (by decide),hs 3 _ (by decide)]
  simp [product]

end Blink

end Optic
end Mol
end Plaquette
