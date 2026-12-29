module

public import Plaquette.CrownMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Eliminate all free times while preserving the order of every mark. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

inductive Motion (K : Double J) : ℕ → ℝ → Double J → Double J → Prop
  | start : Motion K 0 0 1 1
  | free {n : ℕ} {s t : ℝ} {X Y : Double J} (h : Motion K n s X Y) (ht : 0 ≤ t) :
      Motion K n (s+t) (X * waitFor K t) Y
  | mark {n : ℕ} {s : ℝ} {X Y B : Double J} (h : Motion K n s X Y) (hb : Simple B) :
      Motion K (n+1) s (X*B) (Y*B)

namespace Motion
variable [Nonempty J]

theorem path (h : Motion K l s X Y) : Path K s X := by
  induction h with
  | start => exact .mark (by simp)
  | free _ ht ih => exact ih.cat (.free ht)
  | mark _ hb ih => exact (ih.cat (.mark hb.norm)).cast (add_zero _)

theorem norm (h : Motion K l s X Y) : ‖Y‖ ≤ 1 := by
  induction h with
  | start => simp
  | free _ _ ih => exact ih
  | mark _ hb ih => simpa only [one_mul] using product_le ih hb.norm

theorem compare (h : Motion K l s X Y) (hm : Moves K ε) (hu : Path K t U) (hs : s+t=1) :
    |(X*U).trace - (Y*waitFor K s*U).trace| ≤ l*ε*(exp K).trace := by
  induction h generalizing t U with
  | start => simp
  | @free n s t X Y h ht ih =>
    rw [wait_add,Matrix.mul_assoc,← Matrix.mul_assoc Y,Matrix.mul_assoc (Y*_)]
    exact ih ((Path.free ht).cat hu) (by linarith)
  | @mark n s X Y B hw hb ih =>
    have hv := ih ((Path.mark hb.norm).cat hu) (by linarith)
    have ht := hm hb (hu.cat (.mark hw.norm)) (by linarith) hw.path.nn
    simp only [← Matrix.mul_assoc] at ht
    rw [trace_mul_comm _ Y,trace_mul_comm _ Y] at ht
    rw [Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul]
    simp only [Matrix.mul_assoc] at ht hv ⊢
    exact (abs_sub_le _ _ _).trans (add_le_add hv ht)

theorem time (h : Motion K l 1 X Y) (hk : K.IsSymm) (hm : Moves K ε) :
    |X.trace / (exp K).trace - Gibbs.avg K Y| ≤ l * ε := by
  have hh := h.compare hm (Path.mark (U:=1) (by simp)) (by norm_num)
  rw [mul_one,mul_one,wait_one,trace_mul_comm Y] at hh
  change |X.trace / (exp K).trace - (exp K * Y).trace / (exp K).trace| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (exp_trace_pos hk)]
  exact (div_le_iff₀ (exp_trace_pos hk)).mpr hh

end Motion

end Crown
end Plaquette
