module

public import Plaquette.GroveSign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restrictions of the single-side vectors with arbitrary marked pairs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    {o : I → ℕ} {p : J → ℕ}

open Slice
variable (e : I ↪ J) (A : I → α → Sq κ) (B : J → α → Sq κ)

omit [DecidableEq κ] in
theorem swap_marks (ho : Function.Injective o) (hp : Function.Injective p) (u : α) (s : Fock I) (X : Fock I → Sq κ) (Y : Fock J → Sq κ)
    (he : ∀ i ∈ s, B (e i) = A i)
    (hx : ∀ i ∈ s, Y ((s.erase i).map e) = Wedge.sign o (p ∘ e) (s.erase i) • X (s.erase i)) :
    Slice.marks p B u Y (s.map e) = Wedge.sign o (p ∘ e) s • Slice.marks o A u X s := by
  rw [Slice.marks,Slice.marks,Finset.smul_sum]
  have hd := sum_map s e
    (fun j => signAt p j (s.map e) • (B j u * Y ((s.map e).erase j)))
  refine hd.trans (sum_congr rfl fun i hi => ?_)
  rw [erase_map,hx i hi,he i hi,Matrix.mul_smul,smul_smul,smul_smul,erase_sign e ho hp hi]

variable (a : Slice C κ α)
theorem swap_hist (ho : Function.Injective o) (hp : Function.Injective p) (l : List α) (s : Fock I)
    (he : ∀ i ∈ s, B (e i) = A i) (h : Paths C l) :
    a.history p B l h (s.map e) = Wedge.sign o (p ∘ e) s • a.history o A l h s := by
  induction l generalizing s with
  | nil =>
    by_cases hs : s = ∅
    · subst s; simp [history,Wedge.sign]
    · simp [history,hs]
  | cons u l ih =>
    obtain ⟨c,h⟩ := h
    simp only [history_cons,addSlot]
    rw [ih s he,swap_marks e A B ho hp u s _ _ he (fun i _ =>
      ih _ (fun j hj => he j (mem_of_mem_erase hj)) h),Matrix.mul_smul,smul_add]
    split
    · rw [smul_comm]
    · rw [smul_zero]

theorem swap_vec (ho : Function.Injective o) (hp : Function.Injective p) (l : List α) (s : Fock I)
    (he : ∀ i ∈ s, B (e i) = A i) :
    a.vector p B l (s.map e) = Wedge.sign o (p ∘ e) s • a.vector o A l s := by
  funext h
  simp only [vector,Pi.smul_apply,swap_hist e A B a ho hp l s he,trace_smul]

end Grove
end Surface
end Plaquette
