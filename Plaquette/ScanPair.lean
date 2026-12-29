module

public import Plaquette.TagFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Explicit two-label histories at finite mesh. The rightmost time gap includes the step following the last insertion. -/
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


variable (H : Sq κ) (F : Bool → Sq κ) (w r : ℝ)

omit [Nonempty κ] in
theorem unroll_heat (δ : ℝ) (X Y : ℕ → Sq κ) (hz : X 0 = 0)
    (he : ∀ n, X (n+1) = heat H δ * X n + Y n) (n : ℕ) :
    X n = ∑ j ∈ range n, heat H (((n:ℝ)-1-j)*δ) * Y j := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [he,ih,Finset.mul_sum,sum_range_succ]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_assoc,← heat_add,Nat.cast_succ]
      congr 3; ring
    · rw [Nat.cast_succ,show ((n:ℝ)+1-1-n)*δ=0 by ring,heat_zero,one_mul]

theorem scan_empty (n : ℕ) : scan H Bool.toNat F w r n ∅ = heat H ((n:ℝ)*(r*w)) := by
  induction n with
  | zero => simp [scan_start,heat_zero]
  | succ n ih =>
    rw [scan_cons,sum_empty,smul_zero,add_zero,ih,← heat_add,Nat.cast_succ]
    congr 1; ring

theorem scan_one (q : Bool) (n : ℕ) :
    scan H Bool.toNat F w r n {q} = ∑ i ∈ range n, r •
      (heat H (((n:ℝ)-1-i)*(r*w)) * F q * heat H (((i:ℝ)+1)*(r*w))) := by
  let Y := fun i : ℕ => r • (F q * heat H (((i:ℝ)+1)*(r*w)))
  have he (i : ℕ) : scan H Bool.toNat F w r (i+1) {q} =
      heat H (r*w) * scan H Bool.toNat F w r i {q} + Y i := by
    have hh : signAt Bool.toNat q {q} = 1 := by simp [Wedge.sign_eq,Wedge.flip]
    rw [scan_cons,sum_singleton,hh,one_smul,erase_singleton,scan_empty,← heat_add,
      show r*w+i*(r*w) = ((i:ℝ)+1)*(r*w) by ring]
  have hx := unroll_heat H (r*w) (fun j => scan H Bool.toNat F w r j {q}) Y
    (by simp [scan_start]) he n
  exact hx.trans (sum_congr rfl fun i _ => by unfold Y; rw [Matrix.mul_smul,← Matrix.mul_assoc])

def pairBody (F : Bool → Sq κ) (T : Sq κ) :=
  F false * T * F true - F true * T * F false

def rawPair (n j i : ℕ) :=
  heat H (((n:ℝ)-1-j)*(r*w)) *
    pairBody F (heat H (((j:ℝ)-i)*(r*w))) * heat H (((i:ℝ)+1)*(r*w))

def openPair (j : ℕ) :=
  r • (F false * (heat H (r*w) * scan H Bool.toNat F w r j {true}) -
    F true * (heat H (r*w) * scan H Bool.toNat F w r j {false}))

theorem new_pair (j : ℕ) : scan H Bool.toNat F w r (j+1) univ =
    heat H (r*w) * scan H Bool.toNat F w r j univ + openPair H F w r j := by
  have h₀ : signAt Bool.toNat false univ = 1 := by norm_num [Wedge.sign_eq,Fintype.prod_bool,Wedge.flip]
  have h₁ : signAt Bool.toNat true univ = -1 := by norm_num [Wedge.sign_eq,Fintype.prod_bool,Wedge.flip]
  rw [scan_cons,Fintype.sum_bool,h₀,h₁,neg_one_smul,one_smul,
    show (univ : Fock Bool).erase false = {true} by decide,
    show (univ : Fock Bool).erase true = {false} by decide,openPair,sub_eq_add_neg,add_comm (-_)]

theorem scan_all (n : ℕ) :
    scan H Bool.toNat F w r n univ =
      ∑ j ∈ range n, ∑ i ∈ range j, (r^2) • rawPair H F w r n j i := by
  refine (unroll_heat H (r*w) (fun k => scan H Bool.toNat F w r k univ) (openPair H F w r)
    (by rw [scan_start,ite_eq_right univ_nonempty.ne_empty]) (new_pair H F w r) n).trans ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [openPair,scan_one,Finset.mul_sum,← sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : heat H (r*w) * heat H (((j:ℝ)-1-i)*(r*w)) = heat H (((j:ℝ)-i)*(r*w)) := by
    rw [← heat_add]; congr 1; ring
  simp only [Matrix.mul_smul]
  rw [← Matrix.mul_assoc (heat H (r*w)),
    ← Matrix.mul_assoc (heat H (r*w)),he,← Matrix.mul_assoc (heat H (r*w)),
    ← Matrix.mul_assoc (heat H (r*w)),he]
  simp only [rawPair,pairBody,Matrix.mul_smul,← Matrix.mul_assoc,mul_sub,sub_mul,
    smul_sub,smul_smul,sq]

end Surface
end Plaquette
