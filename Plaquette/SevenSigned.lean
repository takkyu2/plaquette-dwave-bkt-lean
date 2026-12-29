module

public import Plaquette.SevenForm
public import Plaquette.Relocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A real signed particle-hole permutation followed by a site interchange.
The constant phase in the complex convention is immaterial at fixed charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Tensor Matrix
namespace Signed
variable {ι κ ν : Type} (s : Signed ι κ) (t : Signed κ ν)

def chain : Signed ι ν where
  perm := s.perm.trans t.perm
  phase i := s.phase i * t.phase (s.perm i)
  sq i := by rw [mul_mul_mul_comm,s.sq,t.sq,one_mul]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
  [Fintype ι] [Fintype κ] [Fintype ν]

theorem push_chain (A : Sq ι) :
    (s.chain t).push A = t.push (s.push A) := by
  apply (s.chain t).ext
  intro i j
  change (s.chain t).conjugate A _ _ =
    t.conjugate (s.conjugate A) (t.perm (s.perm i)) (t.perm (s.perm j))
  rw [entry,entry,entry]
  simp only [chain]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem pull_dot (x y : κ → ℝ) : s.pull x ⬝ᵥ s.pull y = x ⬝ᵥ y := by
  unfold dotProduct
  rw [← Equiv.sum_comp s.perm (fun j => x j * y j)]
  exact sum_congr rfl fun i _ => by rw [pull,pull,mul_mul_mul_comm,s.sq,one_mul]

theorem pull_act (A : Sq ι) (x : κ → ℝ) : s.pull (s.push A *ᵥ x) = A *ᵥ s.pull x := by
  funext i
  rw [pull,mulVec,dotProduct,← Equiv.sum_comp s.perm,Finset.mul_sum,mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  change s.phase i * (s.conjugate A (s.perm i) (s.perm j) * x (s.perm j)) = _
  rw [entry,pull]
  linear_combination (s.phase j * A i j * x (s.perm j)) * s.sq i

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem pull_smul (r : ℝ) (x : κ → ℝ) : s.pull (r • x) = r • s.pull x := by
  funext i; simp only [pull,Pi.smul_apply,smul_eq_mul]; ring

theorem pull_mode {A : Sq ι} {x : κ → ℝ} {r : ℝ}
    (h : s.push A *ᵥ x = r • x) : A *ᵥ s.pull x = r • s.pull x := by
  rw [← pull_act,h,pull_smul]

end Signed
namespace Seven
open Mirror

def exchange : Equiv.Perm (Fin 7) :=
  ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 4 5)

def orbital (e : Equiv.Perm (Fin 7)) : Equiv.Perm Orb :=
  let s : (Fin 7 × Bool) ≃ Orb :=
    Equiv.ofBijective (Function.uncurry slot)
      (by rw [Fintype.bijective_iff_injective_and_card]; exact ⟨slot_injective,by simp⟩)
  (s.symm.trans (e.prodCongr (Equiv.refl Bool))).trans s

theorem orbital_slot (e : Equiv.Perm (Fin 7)) (i : Fin 7) (b : Bool) :
    orbital e (slot i b) = slot (e i) b := by
  let s : (Fin 7 × Bool) ≃ Orb :=
    Equiv.ofBijective (Function.uncurry slot)
      (by rw [Fintype.bijective_iff_injective_and_card]; exact ⟨slot_injective,by simp⟩)
  change s ((e.prodCongr (Equiv.refl Bool)) (s.symm (s (i,b)))) = s (e i,b)
  rw [Equiv.symm_apply_apply]
  rfl

def pole (i : Fin 7) : ℝ := if i.val < 4 then 1 else -1
def signs : Signs Orb where
  val j := if j.val % 7 < 4 then 1 else -1
  sq j := by split <;> norm_num

theorem signs_eq (i : Fin 7) (b : Bool) : signs.val (slot i b) = pole i := by
  cases b <;> simp [signs,slot,pole,Nat.mod_eq_of_lt i.isLt]

def convert (r : Signs Orb) (e : Equiv.Perm Orb) : Signed (Fock Orb) (Fock Orb) :=
  ((Wedge.change (Equiv.refl _) Fin.val order).chain (holes r)).chain
    (Wedge.change e order Fin.val)

theorem convert_up (r : Signs Orb) (e : Equiv.Perm Orb) (i : Orb) :
    (convert r e).push (create Fin.val i) = r.val i • (create Fin.val (e i))ᵀ := by
  have hh : (holes r).push (create order i) = r.val i • (create order i)ᵀ := by
    rw [← transpose_transpose (create order i),Signed.push_transpose,holes_down,transpose_smul,transpose_transpose]
  rw [convert,Signed.push_chain,Signed.push_chain,
    Wedge.up _ Fin.val_injective order_injective,Equiv.refl_apply,hh,map_smul,
    Signed.push_transpose,Wedge.up _ order_injective Fin.val_injective]

theorem convert_num (r : Signs Orb) (e : Equiv.Perm Orb) (i : Orb) :
    (convert r e).push (number i) = 1 - number (e i) := by
  rw [← occupancy Fin.val,map_mul,Signed.push_transpose,convert_up,transpose_smul,
    transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul,r.sq,one_smul,vacancy]

theorem convert_hop (r : Signs Orb) (e : Equiv.Perm Orb) {i j : Orb} (hne : i ≠ j) :
    (convert r e).push (hop Fin.val i j) =
      (-(r.val i * r.val j)) • hop Fin.val (e j) (e i) := by
  have h := car_mp Fin.val Fin.val_injective (e i) (e j)
  rw [ite_eq_right (e.injective.ne hne),add_eq_zero_iff_eq_neg] at h
  rw [hop,hop,map_mul,Signed.push_transpose,convert_up,convert_up,transpose_smul,
    transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,smul_neg,neg_smul]

def particleHole := convert signs (orbital exchange)

end Seven
end Plaquette
