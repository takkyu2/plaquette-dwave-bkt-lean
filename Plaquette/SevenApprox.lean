module

public import Plaquette.SevenSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! From integer row checks to full-space defect, norm and transition estimates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

def star : ℝ := -(124886614361146 / 10^13)
def core := h 2 (517/1000) 0 1 0

variable (v : Word → ℤ) (n : ℕ)

theorem sample_read : readV (state v n) = fun s => (component v n s : ℝ) / 10^16 :=
  read_back _

theorem support {s : Fock Orb} (h : state v n s ≠ 0) (b : Bool) : nSpin b s = n := by
  obtain ⟨w,rfl⟩ := occ_bijective.surjective s
  change readV (state v n) w ≠ 0 at h
  rw [sample_read] at h
  have g : inBand n w = true := by
    by_contra u
    simp [component,u] at h
  cases b
  · exact ((band_iff n w).mp g).1
  · exact ((band_iff n w).mp g).2

theorem holds (H : Op Orb) (h : ∀ b, Shift (nSpin b) H 0)
    {s : Word} (e : inBand n s ≠ true) : readV (H *ᵥ state v n) s = 0 := by
  unfold readV
  rw [mulVec,dotProduct]
  apply sum_eq_zero
  intro t _
  by_cases g : state v n t = 0
  · rw [g,mul_zero]
  by_cases u : H (occ s) t = 0
  · rw [u,zero_mul]
  have k (b : Bool) : nSpin b (occ s) = n :=
    (sub_eq_zero.mp (h b _ _ u)).trans (support v n g b)
  exact (e ((band_iff _ _).mpr ⟨k false,k true⟩)).elim

theorem sample_rule (r : Rule) (s : Word) :
    readV (r.mat *ᵥ state v n) s =
    (Forge.act (component v n) (r.row s) : ℝ) / 10^16 := by
  rw [r.correct,sample_read,Forge.act_real]
  simp only [Sparse.run_eq,Finset.sum_div,mul_div_assoc]

def defect (A : Op Orb) (u : Vec) : Vec := A *ᵥ u - star • u

theorem one_defect (t : ∀ s, testAt v n s = true) (s : Word) :
    |readV (defect core (state v n)) s| ≤ 1/10^14 := by
  by_cases e : inBand n s = true
  · have b := t s
    simp only [testAt,e,Bool.not_true,Bool.false_or,decide_eq_true_eq] at b
    have j : |(residue v n s : ℝ)| ≤ 10^15 := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast b
    have z : (residue v n s : ℝ) =
        10^29 * readV (defect core (state v n)) s := by
      have q := sample_rule v n center s
      rw [center_eq,smul_mulVec] at q
      change (1000:ℝ) * readV (core *ᵥ state v n) s = _ at q
      rw [residue,Int.cast_add,Int.cast_mul,Int.cast_mul]
      change _ = (10:ℝ)^29 *
          (readV (core *ᵥ state v n) s - star * readV (state v n) s)
      rw [sample_read]
      norm_num [star] at *
      linarith only [q]
    rw [z,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10^29)] at j
    linarith
  · change |readV (core *ᵥ state v n) s - star * readV (state v n) s| ≤ _
    rw [holds v n core (fun b => spin_shift b _ _ _ _ _) e,sample_read]
    simp [component,e]

theorem small_defect (t : ∀ s, testAt v n s = true) :
    defect core (state v n) ⬝ᵥ defect core (state v n) ≤ (2/10^12)^2 := by
  rw [← read_dot,dotProduct]
  refine (sum_le_card_nsmul _ _ ((1/10^14 : ℝ)^2) ?_).trans ?_
  · intro i _
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (one_defect v n t i) _
  · norm_num [Word]

theorem place_charge : diagonal total *ᵥ state v n = (2*(n:ℝ)) • state v n := by
  funext i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases e : state v n i = 0
  · rw [e,mul_zero,mul_zero]
  rw [total_eq,support v n e,support v n e,two_mul]

theorem place_norm :
    state v n ⬝ᵥ state v n = ((∑ s, size v n s : ℤ) : ℝ) / 10^32 := by
  rw [← read_dot,sample_read,dotProduct,Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [size,Int.cast_mul]
  ring

theorem place_pair :
    state v 4 ⬝ᵥ (pairD *ᵥ state v 3) =
    ((∑ s, overlap v s : ℤ) : ℝ) / (8*10^32) := by
  rw [pair_eq,smul_mulVec,dotProduct_smul,← read_dot,sample_read,dotProduct,
    smul_eq_mul,Finset.mul_sum,Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sample_rule,overlap]
  split
  · rename_i e
    rw [beq_iff_eq.mp e]
    simp
  · rw [Int.cast_mul]
    ring

end Seven
end Plaquette
