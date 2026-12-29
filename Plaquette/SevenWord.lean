module

public import Plaquette.Sparse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The 16384 occupation words and the Fock basis are in bijection.
The sparse rules below are derived directly from the signed creation matrices. -/

@[expose] public section

open Finset Matrix
namespace Plaquette
namespace Seven

open Sparse
abbrev Orb := Fin 14
-- Use a noncomputable enumeration in operator identities. Its equality to
-- the ordinary Fin enumeration follows by subsingleton elimination. This
-- keeps kernel conversion from materializing the powerset in matrix sums.
abbrev standardOrb : Fintype Orb := inferInstance
noncomputable scoped instance (priority := high) orbEnum : Fintype Orb :=
  Fintype.ofFinite Orb

theorem canonicalEnum : orbEnum = standardOrb := Subsingleton.elim _ _

@[simp] theorem card_orb : Fintype.card Orb = 14 := by
  rw [canonicalEnum]
  exact Fintype.card_fin 14

abbrev Word := Fin 16384
abbrev Vec := Fock Orb → ℝ
abbrev Rw := Row 16384

noncomputable def occ (s : Word) : Fock Orb := univ.filter fun i => s.val.testBit i.val

@[simp] theorem mem_occ {s : Word} {i : Orb} :
    i ∈ occ s ↔ s.val.testBit i.val := by simp [occ]

theorem occ_bijective : Function.Bijective occ := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Fock,Word,Fintype.card_finset]⟩
  intro s t h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 14
  · have hh : (⟨j,hj⟩ : Orb) ∈ occ s ↔ (⟨j,hj⟩ : Orb) ∈ occ t := by rw [h]
    apply Bool.eq_iff_iff.mpr
    simpa only [mem_occ] using hh
  · have ht : 16384 ≤ 2^j := le_trans (by decide : 16384 ≤ 2^14)
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj))
    have hz (v : Word) : v.val.testBit j = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => (v.isLt.trans_le ht).not_ge
        (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr e))
    rw [hz s,hz t]

noncomputable def equiv : Word ≃ Fock Orb := Equiv.ofBijective occ occ_bijective

def flip (i : Orb) (s : Word) : Word :=
  ⟨s.val ^^^ 2^i.val, Nat.xor_lt_two_pow (n := 14) s.isLt (Nat.pow_lt_pow_right
    (by decide) i.isLt)⟩

theorem bit_flip (i j : Orb) (s : Word) (h : j ≠ i) :
    (flip i s).val.testBit j.val = s.val.testBit j.val := by
  simp [flip, Nat.testBit_xor,Fin.val_ne_of_ne (Ne.symm h)]

theorem occ_plus {i : Orb} {s : Word} (h : i ∉ occ s) :
    occ (flip i s) = insert i (occ s) := by
  ext j
  by_cases e : j = i
  · subst j
    simp [mem_occ] at h
    simp [flip,Nat.testBit_xor,h]
  · simp [e,bit_flip _ _ _ e]

theorem occ_minus {i : Orb} {s : Word} (h : i ∈ occ s) :
    occ (flip i s) = (occ s).erase i := by
  ext j
  by_cases e : j = i
  · subst j
    rw [mem_occ] at h
    simp [flip,Nat.testBit_xor,h]
  · simp [e,bit_flip _ _ _ e]

def sign (s : Word) : ℕ → ℤ
  | 0 => 1
  | k+1 => if s.val.testBit k then -sign s k else sign s k

noncomputable def cut (s : Word) (k : ℕ) := (occ s).filter (fun i => i.val < k)

theorem sign_cut (s : Word) (k : ℕ) (h : k ≤ 14) :
    (sign s k : ℝ) = (-1 : ℝ) ^ (cut s k).card := by
  induction k with
  | zero => simp [cut,sign]
  | succ k ih =>
    let i : Orb := ⟨k,h⟩
    have hi : i ∉ cut s k := fun e => lt_irrefl k (mem_filter.mp e).2
    have he : cut s (k+1) = if s.val.testBit k then insert i (cut s k) else cut s k := by
      ext j
      by_cases a : j = i
      · subst j
        split <;> rename_i e <;> simp [cut,i,e]
      · have b := Fin.val_ne_of_ne a
        change j.val ≠ k at b
        have c : j.val < k+1 ↔ j.val < k := by omega
        split <;> simp only [cut,mem_filter,mem_insert,c,a,false_or]
    rw [sign,he]
    split
    · rw [Int.cast_neg,ih (by omega),card_insert_of_notMem hi,pow_succ, mul_neg_one]
    · exact ih (by omega)

theorem sign_eq (s : Word) (i : Orb) :
    (sign s i.val : ℝ) = signAt Fin.val i (occ s) := sign_cut s i.val i.isLt.le

theorem sign_erase (s : Fock Orb) (i : Orb) :
    signAt Fin.val i (s.erase i) = signAt Fin.val i s := by
  have he : (s.erase i).filter (fun j => j.val < i.val) =
      s.filter (fun j => j.val < i.val) := by
    ext j
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => (ne_of_lt h.2) (congrArg Fin.val e),h.1⟩,h.2⟩⟩
  rw [signAt,signAt,he]

def plus (i : Orb) (s : Word) : Rw :=
  if s.val.testBit i.val then [] else [(flip i s, sign s i.val)]

def minus (i : Orb) (s : Word) : Rw :=
  if s.val.testBit i.val then [(flip i s, sign s i.val)] else []

noncomputable def readV (x : Vec) (s : Word) := x (occ s)

noncomputable section

theorem read_ann (i : Orb) (x : Vec) (s : Word) :
    readV ((create Fin.val i)ᵀ *ᵥ x) s = run (plus i s) (readV x) := by
  unfold readV plus
  rw [mulVec,dotProduct]
  by_cases h : i ∈ occ s
  · simp [mem_occ.mp h,create,h]
  · rw [ite_eq_right (mt mem_occ.mpr h),run_cons,run_nil,add_zero,sign_eq,occ_plus h]
    simp only [transpose_apply, create_col _ _ _ h,ite_mul,zero_mul,sum_ite_eq',
      mem_univ,ite_true]

theorem read_create (i : Orb) (x : Vec) (s : Word) :
    readV (create Fin.val i *ᵥ x) s = run (minus i s) (readV x) := by
  unfold readV minus
  rw [mulVec,dotProduct]
  by_cases h : i ∈ occ s
  · rw [ite_eq_left (mem_occ.mp h),run_cons,run_nil,add_zero,sign_eq,occ_minus h]
    have hr (t : Fock Orb) : create Fin.val i (occ s) t =
        if t = (occ s).erase i then signAt Fin.val i (occ s) else 0 := by
      simpa only [transpose_apply,sign_erase] using erase_col Fin.val i t h
    simp only [hr,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  · rw [ite_eq_right (mt mem_occ.mpr h),run_nil]
    apply sum_eq_zero
    intro t _
    have he : occ s ≠ insert i t := fun e => h (by rw [e]; simp)
    simp [create,he]

def ident (s : Word) : Rw := atom s

theorem injective_read : Function.Injective readV := by
  intro x y h
  funext s
  obtain ⟨t,rfl⟩ := occ_bijective.surjective s
  exact congrFun h t

end
end Seven
end Plaquette
