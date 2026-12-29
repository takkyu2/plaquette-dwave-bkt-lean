module

public import Plaquette.MolSpark
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A source of index k changes electron number by exactly 2k, including negative k. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

variable {B₀ : Tag J → Rep κ} {i j : Tag J} {k : ℤ} {p : ℕ}

theorem source_charge (u : Bool) : lie numberOp (Cellar.source u) =
    (2*(degree u:ℝ)) • Cellar.source u := by
  have hs : Shift Seven.total pairD (2*(1:ℝ)) := by
    rw [sum_one]; exact D_shift Fin.val (fun _ _ => rfl)
  cases u
  · simp only [Cellar.source,Bool.false_eq_true,ite_false,degree,Int.cast_neg,Int.cast_one,lie,
      bracket hs.transpose,add_sub_cancel_left,mul_neg]
  simp only [Cellar.source,ite_true,degree,Int.cast_one,lie,bracket hs,add_sub_cancel_left]

omit [DecidableEq J] in
theorem stack_charge (hb : Back B₀) (f : ℕ → Tag J) (u : Bool) (p : ℕ) :
    lie (localN B₀) (stack (fun i => sourceAt B₀ f i u) p) =
      (2*((p:ℝ)*degree u)) • stack (fun i => sourceAt B₀ f i u) p := by
  induction p with
  | zero => simp [stack,lie]
  | succ p ih =>
    rw [stack,lie_mul,ih]
    simp only [sourceAt,localN_one hb,source_charge,map_smul,Matrix.mul_smul,Matrix.smul_mul,
      Nat.cast_add,Nat.cast_one]
    module

omit [DecidableEq J] in
theorem ribbon_charge (hb : Back B₀) (f : ℕ → Tag J) (k : ℤ) :
    lie (localN B₀) (ribbon (sourceAt B₀ f) k) = (2*(k:ℝ)) • ribbon (sourceAt B₀ f) k := by
  have he := congrArg (Int.cast (R:=ℝ)) (upwards_signed k)
  rw [Int.cast_mul,Int.cast_natCast] at he
  rw [ribbon,stack_charge hb,he]

theorem trace_charged {X N H : Sq κ} (hc : Commute N H)
    (h : lie N X = (2*(k:ℝ)) • X) (hk : k ≠ 0) : (exp H*X).trace = 0 := by
  have hz : (exp H * lie N X).trace = 0 := by
    rw [lie,mul_sub,trace_sub,← Matrix.mul_assoc,hc.exp_right.symm.eq,Matrix.mul_assoc,
      trace_mul_comm,Matrix.mul_assoc,sub_self]
  rw [h,Matrix.mul_smul,trace_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact mul_ne_zero (by norm_num) (by exact_mod_cast hk))

end Cellar.Wire
end Mol
end Plaquette
