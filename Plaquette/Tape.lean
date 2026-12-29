module

public import Plaquette.TracePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Trace estimate for a uniform lattice of arbitrarily many time slices. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Board Classical

def Tape (H : Sq κ) (δ : ℝ) (n : ℕ) (A : Sq κ) : Prop :=
  ∃ s : Finset (Sq κ), Stable s ∧ A ∈ words s (n+n) ∧
    ∀ Y ∈ s, ∃ B : Sq κ, ‖B‖ ≤ 1 ∧ (Y = B * heat H δ ∨ Y = (B * heat H δ)ᵀ)

variable {H A B : Sq κ} {δ : ℝ} {m n : ℕ}

theorem word_widen {s u : Finset (Sq κ)} (h : s ⊆ u) : words s m ⊆ words u m := by
  induction m with
  | zero => rw [words,words]
  | succ m ih =>
    intro W hW
    obtain ⟨X,hX,Y,hY,rfl⟩ := Board.succ.mp hW
    exact Board.succ.mpr ⟨X,h hX,Y,ih hY,rfl⟩

theorem Tape.concat (ha : Tape H δ m A) (hb : Tape H δ n B) :
    Tape H δ (m+n) (A*B) := by
  obtain ⟨s,hs,ha,hx⟩ := ha
  obtain ⟨t,ht,hb,hy⟩ := hb
  refine ⟨s ∪ t,?_,?_,?_⟩
  · intro X h
    exact mem_union.mpr ((mem_union.mp h).imp (hs X) (ht X))
  · rw [show m+n+(m+n)=m+m+(n+n) by omega]
    exact combine (word_widen subset_union_left ha) (word_widen subset_union_right hb)
  · intro X h
    exact (mem_union.mp h).elim (hx X) (hy X)

theorem heat_pow (H : Sq κ) (δ : ℝ) (n : ℕ) :
    heat H δ ^ n = heat H (n*δ) := by
  rw [heat,heat,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_neg]

theorem tape_one [Nonempty κ] (H : Sq κ) (δ : ℝ) (ha : ‖A‖ ≤ 1) (n : ℕ) :
    Tape H δ (n+1) (A * heat H (((n:ℝ)+1)*(2*δ))) := by
  let E := heat H δ
  let s : Finset (Sq κ) := {A*E,(A*E)ᵀ,E,Eᵀ}
  refine ⟨s,?_,?_,?_⟩
  · intro X h
    simp only [s,mem_insert,mem_singleton] at h ⊢
    rcases h with rfl|rfl|rfl|rfl <;> simp
  · refine Board.succ.mpr ⟨A*E,by simp [s],_,Board.power (show E ∈ s by simp [s]) (n+1+n),?_⟩
    rw [Matrix.mul_assoc,← pow_succ',heat_pow]
    push_cast
    ring_nf
  · intro X h
    simp only [s,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨A,ha,.inl rfl⟩
    · exact ⟨A,ha,.inr rfl⟩
    · exact ⟨1,(by simp),.inl (one_mul _).symm⟩
    · exact ⟨1,(by simp),.inr (congrArg Matrix.transpose (one_mul _).symm)⟩

theorem Tape.cap (h : H.IsSymm) (ht : Tape H δ n A) (hn : 0 < n) :
    A.trace ≤ partition H (n*(2*δ)) := by
  obtain ⟨s,hs,ha,hx⟩ := ht
  obtain ⟨Y,hy,hb⟩ := Board.maximum hs hn ha
  obtain ⟨B,hB,he⟩ := hx Y hy
  have hu := letter_cost n hB (heat H δ)
  rw [heat_tr,h.eq,← heat_add,← two_mul,heat_pow] at hu
  refine hb.trans ?_
  rcases he with rfl|rfl
  · exact hu
  · rw [transpose_transpose,trace_switch_pow]
    exact hu

end Time

end Lattice
end Plaquette
