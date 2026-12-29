module

public import Plaquette.SlotMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Constant-coefficient time blocks of the signed surface expansion. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


variable {C α : Type} [Fintype C] [DecidableEq C]


def markScale (A : ι → α → Sq κ) (r : ℝ) := fun i u => r • A i u

namespace Slice
variable (a : Slice C κ α) (P : Sq κ) (A B : ι → α → Sq κ) (u : α)

def dilute (r : ℝ) : Slice C κ α where
  stay u := 1 + r • a.stay u
  pass u i := Real.sqrt r • a.pass u i

omit [Fintype C] [DecidableEq C] in
theorem dilute_grade (h : Graded a P) (r : ℝ) : Graded (a.dilute r) P where
  square := h.square
  stay u := Grade.add (show Grade P 1 1 by simp [Grade]) ((h.stay u).scale _)
  pass u i := (h.pass u i).scale _

def rate (u : α) := a.stay u ⊗ₖ (1:Sq κ) + (1:Sq κ) ⊗ₖ a.stay u +
  ∑ i, a.pass u i ⊗ₖ a.pass u i

def speed : Slot (κ × κ) ι where
  base := a.rate u
  L i := (A i u * P) ⊗ₖ (1:Sq κ)
  R j := P ⊗ₖ B j u
  LR _ _ := 0

def quad : Slot (κ × κ) ι where
  base := a.stay u ⊗ₖ a.stay u
  L i := (A i u * P) ⊗ₖ a.stay u
  R j := (a.stay u * P) ⊗ₖ B j u
  LR i j := A i u ⊗ₖ B j u

omit [Fintype κ] [DecidableEq C] in
theorem dilute_rate {r : ℝ} (hr : 0 ≤ r) :
    (a.dilute r).bulk u = 1 + r • a.rate u + r^2 • (a.stay u ⊗ₖ a.stay u) := by
  simp only [bulk,dilute,rate,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,
    smul_add,one_kronecker_one,smul_smul,← sq,Real.sq_sqrt hr,Finset.smul_sum]
  abel

omit [DecidableEq C] [DecidableEq ι] [Fintype ι] in
theorem dilute_step {r : ℝ} (hr : 0 ≤ r) :
    (a.dilute r).slot P (markScale A r) (markScale B r) u =
      (a.speed P A B u).poly r (a.quad P A B u) := by
  unfold slot speed Slot.poly quad
  rw [dilute_rate a _ hr]
  simp only [markScale,dilute,Matrix.smul_mul,add_mul,one_mul,add_kronecker,kronecker_add,
    smul_kronecker,kronecker_smul,smul_add,smul_smul,← sq,smul_zero,zero_add]

variable (o : ι → ℕ) (h : Graded a P) (hx : ∀ i u, Grade P (A i u) (-1))

include h hx in
theorem append_n {r : ℝ} (hr : 0 ≤ r) (l : List α) (n : ℕ) :
    (a.dilute r).kernel P o (markScale A r) (markScale B r) (List.replicate n u ++ l) =
      (approx ((a.speed P A B u).operator o) ((a.quad P A B u).operator o) r ^ n)
        ((a.dilute r).kernel P o (markScale A r) (markScale B r) l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,kernel_cons (a.dilute r) P o (markScale A r) (markScale B r) u (a.dilute_grade P h r)
      (fun i w => (hx i w).scale r),ih,pow_succ',dilute_step a P A B u hr,
      ← Slot.poly_op]
    rfl

end Slice

end Surface
end Plaquette
