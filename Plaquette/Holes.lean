module

public import Plaquette.Wedge
import Mathlib.Tactic.Ring

/-! The particle-hole transform on the right half and the parity
correction on the left are signed permutations of the Fock basis. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Mirror

structure Signs (ι : Type) where
  val : ι → ℝ
  sq : ∀ i, val i * val i = 1

variable {ι : Type} [Fintype ι] [DecidableEq ι] (r : Signs ι)

def parity (ι : Type) [DecidableEq ι] : Op ι := diagonal fun s => (-1:ℝ)^s.card

omit [Fintype ι] in
theorem parity_T : (parity ι)ᵀ = parity ι := diagonal_transpose _

theorem parity_sq : parity ι * parity ι = 1 := by
  rw [parity,diagonal_mul_diagonal]
  simp [← mul_pow]

def turn (s : Fock ι) := (-1:ℝ)^(s.card.choose 2)

omit [DecidableEq ι] [Fintype ι] in
theorem turn_sq (s : Fock ι) : turn s * turn s = 1 := by simp [turn,← mul_pow]

omit [Fintype ι] in
theorem turn_insert {s : Fock ι} {i : ι} (hi : i ∉ s) :
    turn (insert i s) = (-1:ℝ)^s.card * turn s := by
  simp [turn,card_insert_of_notMem hi,Nat.choose_succ_succ,pow_add]

theorem turn_entry (i : ι) (s t : Fock ι) :
    turn s * turn t * (create order i * parity ι) s t = create order i s t := by
  rw [parity,mul_diagonal]
  simp only [create,of_apply]
  split
  · next h =>
    obtain ⟨hi,rfl⟩ := h
    rw [turn_insert hi,mul_assoc _ (turn t) (turn t),turn_sq,mul_one,mul_left_comm,
      ← mul_pow,neg_one_mul,neg_neg,one_pow,mul_one]
  · simp

def shell (t : Fock ι) := ∏ i ∈ t, (r.val i * signAt order i univ)

omit [DecidableEq ι] in
theorem shell_sq (s : Fock ι) : shell r s * shell r s = 1 := by
  rw [shell,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [mul_mul_mul_comm,r.sq,sign_square,one_mul]

theorem complement_sign (i : ι) (s : Fock ι) :
    signAt order i univ = signAt order i s * signAt order i sᶜ := by
  simp only [Wedge.sign_eq,prod_mul_prod_compl]

theorem hole_sign {s : Fock ι} {i : ι} (hi : i ∉ s) :
    shell r s * shell r (insert i s) * (r.val i * signAt order i s) =
    signAt order i (insert i s)ᶜ := by
  have he : shell r (insert i s) = (r.val i * signAt order i univ) * shell r s :=
    prod_insert hi
  rw [he,mul_left_comm (shell r s),shell_sq,mul_one,mul_mul_mul_comm,r.sq,one_mul,
    complement_sign i (insert i s),sign_insert order i hi,ite_eq_right (lt_irrefl _),
    one_mul,mul_right_comm,sign_square,one_mul]

theorem hole_entry (i : ι) (s t : Fock ι) :
    shell r s * shell r t * (r.val i • (create order i)ᵀ) s t =
      create order i sᶜ tᶜ := by
  have he : i ∉ s ∧ t = insert i s ↔ i ∉ tᶜ ∧ sᶜ = insert i tᶜ := by
    constructor
    · rintro ⟨hi,rfl⟩
      simp [compl_insert,insert_erase (mem_compl.mpr hi)]
    · rintro ⟨hi,hs⟩
      have ht := mem_compl.mpr hi
      rw [compl_compl] at ht
      have hu : s = t.erase i := by
        simpa only [compl_insert,compl_compl] using congrArg (·ᶜ) hs
      rw [hu]
      exact ⟨notMem_erase _ _,(insert_erase ht).symm⟩
  simp only [Matrix.smul_apply,smul_eq_mul,transpose_apply,create,of_apply,← he]
  split
  · next h =>
    obtain ⟨hi,rfl⟩ := h
    exact hole_sign r hi
  · simp

end Mirror
end Plaquette
