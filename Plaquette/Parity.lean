module

public import Plaquette.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The local parity string and number commutator. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def C (i : Orb) := create Fin.val i
def ones : Orb → ℝ := fun _ => 1
def parity : Op Orb := diagonal fun s => (-1:ℝ)^s.card

theorem spin_sum {M : Type} [AddCommMonoid M] (f : Orb → M) :
    (∑ j, (f (slot j false) + f (slot j true))) = ∑ i, f i := by
  let E : Fin 4 × Bool ≃ Orb := Equiv.ofBijective (Function.uncurry slot)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨slot_injective,by simp [Orb]⟩)
  rw [← Equiv.sum_comp E f,Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by rw [Fintype.sum_bool,add_comm]; rfl

theorem charge_one (s : Fock Orb) : charge ones s = (s.card:ℝ) := by simp [charge,ones]

theorem electron_diag : electrons.mat = diagonal (charge ones) := by
  rw [electrons_eq,spin_sum number]
  ext s t
  rw [Matrix.sum_apply]
  by_cases h : s = t
  · subst t
    simp [number,charge_one]
  · simp [number,diagonal_apply_ne _ h]

theorem number_sym : electrons.mat.IsSymm := by rw [electron_diag,IsSymm,diagonal_transpose]

theorem bracket {A : Op Orb} {z : ℝ} (h : Shift (charge ones) A z) :
    electrons.mat * A = A * electrons.mat + z • A := by
  ext s t
  rw [electron_diag,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases w : A s t = 0
  · simp [w]
  rw [← h _ _ w]
  ring

theorem base_shift (l : Levels) (U d : ℝ) : Shift (charge ones) (base l U d) 0 := by
  have ht (i j : Fin 4) : Shift (charge ones) (transfer2 i j).mat 0 := by
    rw [tr2_eq]
    refine Shift.sum fun b _ => ?_
    simpa only [ones,sub_self] using hop_shift Fin.val ones (slot j b) (slot i b)
  have h₁ : Shift (charge ones) (1:Op Orb) 0 := by
    intro s t hn
    by_cases h : s = t
    · rw [h,sub_self]
    · exact (hn (one_apply_ne h)).elim
  have hn := number_shift ones
  rw [base,shifted,localH,bare,unit_eq,diag_eq,doubles_eq,electrons_eq]
  simp only [sub_eq_add_neg,← neg_smul]
  refine Shift.add (Shift.add (Shift.add (Shift.add ?_ ?_) ?_) ?_) (h₁.smul _)
  · simpa only [neg_one_smul] using (Shift.sum (d := univ)
      fun i _ => (ht i (i+1)).both).smul (-1)
  · apply Shift.smul
    simpa only [neg_one_smul] using ((ht 0 2).both.add (ht 1 3).both).smul (-1)
  · exact Shift.smul (Shift.sum fun i _ => by
      simpa only [add_zero] using (hn (slot i false)).mul (hn (slot i true))) _
  · exact Shift.smul (Shift.sum fun i _ => (hn _).add (hn _)) _

theorem base_comm (l : Levels) (U d : ℝ) :
    electrons.mat * base l U d = base l U d * electrons.mat := by
  simpa only [zero_smul,add_zero] using bracket (base_shift l U d)

variable {x : Vec} {n : ℝ}

theorem raise (hx : electrons.mat *ᵥ x = n • x) (i : Orb) :
    electrons.mat *ᵥ (C i *ᵥ x) = (n+1) • (C i *ᵥ x) := by
  rw [C,mulVec_mulVec,bracket (create_shift Fin.val ones i),add_mulVec,← mulVec_mulVec,
    hx,mulVec_smul,smul_mulVec,add_smul]
  rfl

theorem lowerN (hx : electrons.mat *ᵥ x = n • x) (i : Orb) :
    electrons.mat *ᵥ ((C i)ᵀ *ᵥ x) = (n-1) • ((C i)ᵀ *ᵥ x) := by
  rw [C,mulVec_mulVec,bracket (create_shift Fin.val ones i).transpose,add_mulVec,
    ← mulVec_mulVec,hx,mulVec_smul,smul_mulVec,sub_eq_add_neg,add_smul]
  rfl

theorem parity_sym : parity.IsSymm := diagonal_transpose _
theorem parity_sq : parity * parity = 1 := by
  rw [parity,diagonal_mul_diagonal]
  simp [← mul_pow]

theorem parity_C (i : Orb) : parity * C i = -(C i * parity) := by
  ext s t
  rw [parity,diagonal_mul,Matrix.neg_apply,mul_diagonal,C,create,of_apply]
  by_cases h : i ∉ t ∧ s = insert i t
  · rw [ite_eq_left h,h.2,card_insert_of_notMem h.1,pow_succ]
    ring
  · rw [ite_eq_right h,mul_zero,zero_mul,neg_zero]

theorem parity_D (i : Orb) : parity * (C i)ᵀ = -((C i)ᵀ * parity) := by
  have h := congrArg Matrix.transpose (parity_C i)
  rw [transpose_mul,transpose_neg,transpose_mul,parity_sym.eq] at h
  rw [h,neg_neg]

theorem parity_charge {m : ℕ} (hx : electrons.mat *ᵥ x = (m:ℝ) • x) :
    parity *ᵥ x = ((-1:ℝ)^m) • x := by
  funext s
  rw [parity,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  have e := congrFun hx s
  rw [electron_diag,mulVec_diagonal,charge_one,Pi.smul_apply,smul_eq_mul] at e
  by_cases he : x s = 0
  · rw [he,mul_zero,mul_zero]
  have hh : s.card = m := by exact_mod_cast mul_right_cancel₀ he e
  rw [hh]

theorem even_s (l : Levels) : parity *ᵥ sUnit l = sUnit l := by
  simpa using parity_charge (m := 2) (by simpa using s_charge l : electrons.mat *ᵥ sUnit l = _)

theorem even_b (l : Levels) : parity *ᵥ bUnit l = bUnit l := by
  simpa [show (-1:ℝ)^4 = 1 by norm_num] using parity_charge (m := 4) (by simpa using b_charge l : electrons.mat *ᵥ bUnit l = _)

end Local
end Plaquette
