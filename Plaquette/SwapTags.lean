module

public import Plaquette.RemoveMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The sign for moving a group of external tags. In particular two even groups can be exchanged. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]


variable (o : ι → ℕ) (e : ι ≃ ι)

def reSign (s : Fock ι) := Wedge.sign o (o ∘ e) s

omit [DecidableEq ι] in
theorem reSign_sq (s : Fock ι) : reSign o e s * reSign o e s = 1 := Wedge.sq _ _ _

theorem reSign_erase (ho : Function.Injective o) (s : Fock ι) (i : ι) (hi : i ∈ s) :
    signAt o (e i) (e.finsetCongr s) * reSign o e (s.erase i) =
      reSign o e s * signAt o i s := by
  have he := Wedge.insertion ho (ho.comp e.injective) (notMem_erase i s)
  rw [insert_erase hi] at he
  have hh (p : ι → ℕ) : signAt p i s = signAt p i (s.erase i) := by
    have hx := sign_insert p i (notMem_erase i s)
    rwa [insert_erase hi,ite_eq_right (lt_irrefl _),one_mul] at hx
  rw [Wedge.sign_map,hh,← he,hh o,reSign,reSign]
  rw [show ∀ a b c : ℝ, a*b*c*b = a*(b*b)*c by intros; ring,Wedge.sq,mul_one]

variable (A B : ι → α → Sq κ)

omit [DecidableEq κ] in
theorem swap_marks (ho : Function.Injective o) (u : α) (s : Fock ι) (X Y : Fock ι → Sq κ)
    (he : ∀ i ∈ s, B (e i) = A i)
    (hx : ∀ i ∈ s, Y (e.finsetCongr (s.erase i)) = reSign o e (s.erase i) • X (s.erase i)) :
    Slice.marks o B u Y (e.finsetCongr s) = reSign o e s • Slice.marks o A u X s := by
  rw [Slice.marks,Slice.marks,Finset.smul_sum]
  have hd := sum_map s e.toEmbedding
    (fun j => signAt o j (e.finsetCongr s) • (B j u * Y ((e.finsetCongr s).erase j)))
  refine hd.trans (sum_congr rfl fun i hi => ?_)
  have hh : (e.finsetCongr s).erase (e i) = e.finsetCongr (s.erase i) := by
    ext k; obtain ⟨k,rfl⟩ := e.surjective k
    simp [Equiv.finsetCongr_apply]
  change signAt o (e i) _ • (B (e i) u * Y ((e.finsetCongr s).erase (e i))) = _
  rw [hh,hx i hi,he i hi,Matrix.mul_smul,smul_smul,smul_smul,reSign_erase o e ho s i hi]

variable (a : Slice C κ α)
theorem Slice.swap_hist (ho : Function.Injective o) (l : List α) (s : Fock ι)
    (he : ∀ i ∈ s, B (e i) = A i) (h : Paths C l) :
    a.history o B l h (e.finsetCongr s) = reSign o e s • a.history o A l h s := by
  induction l generalizing s with
  | nil =>
    by_cases hs : s = ∅
    · subst s; simp [history,Equiv.finsetCongr_apply,reSign,Wedge.sign]
    · simp [history,Equiv.finsetCongr_apply,hs]
  | cons u l ih =>
    obtain ⟨c,h⟩ := h
    simp only [history_cons,addSlot]
    rw [ih s he,swap_marks o e A B ho u s _ _ he (fun i _ =>
      ih _ (fun j hj => he j (mem_of_mem_erase hj)) h),Matrix.mul_smul,smul_add]
    split
    · rw [smul_comm]
    · rw [smul_zero]

theorem Slice.swap_vec (ho : Function.Injective o) (l : List α) (s : Fock ι)
    (he : ∀ i ∈ s, B (e i) = A i) :
    a.vector o B l (e.finsetCongr s) = reSign o e s • a.vector o A l s := by
  funext h
  simp only [vector,Pi.smul_apply,Slice.swap_hist o e A B a ho l s he,trace_smul]

end Surface
end Plaquette
