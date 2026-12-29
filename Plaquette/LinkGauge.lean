module

public import Plaquette.Deformation
import Mathlib.Tactic.Ring

/-! Exact complex charge gauge at the level of electron operators. -/

@[expose] public section
noncomputable section

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Plaquette

variable {J : Type} {n : ℕ}

def chg (v : J → ℝ) (u : ℂ) (M : CM J) : CM J :=
  Matrix.of fun i j => Complex.exp (u * ↑(v i - v j)) * M i j

variable (v : J → ℝ) (u : ℂ)

theorem chg_add (A B : CM J) : chg v u (A+B) = chg v u A + chg v u B := by
  ext; simp [chg,mul_add]

theorem chg_sum {α : Type} (s : Finset α) (f : α → CM J) :
    chg v u (∑ a ∈ s, f a) = ∑ a ∈ s, chg v u (f a) := by
  ext; simp only [chg, of_apply, Matrix.sum_apply,Finset.mul_sum]

theorem chg_smul (A : CM J) (z : ℂ) : chg v u (z • A) = z • chg v u A := by
  ext; simp [chg,mul_left_comm]

theorem Shift.chg_eq {v : J → ℝ} {A : Matrix J J ℝ} {p : ℝ} (h : Shift v A p) (z : ℂ) :
    chg v z (liftR A) = Complex.exp (z * p) • liftR A := by
  ext i j
  by_cases e : A i j = 0
  · simp [chg, e]
  · simp only [chg, of_apply, h i j e, Matrix.smul_apply,smul_eq_mul]

variable [Fintype J]

theorem chg_mul (A B : CM J) : chg v u (A * B) = chg v u A * chg v u B := by
  ext i j
  simp only [chg, of_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sub_add_sub_cancel (v i) (v k) (v j),Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem chg_trace (A : CM J) : (chg v u A).trace = A.trace := by
  simp [trace,chg]

variable [DecidableEq J]

theorem chg_pow (A : CM J) (k : ℕ) : chg v u (A^k) = (chg v u A)^k := by
  induction k with
  | zero =>
    ext i j
    by_cases e : i = j <;> simp [e,chg,Matrix.one_apply]
  | succ k ih => rw [pow_succ, chg_mul, ih, pow_succ]

theorem chg_exp (A : CM J) : chg v u (exp A) = exp (chg v u A) := by
  ext i j
  refine HasSum.unique ?_ (exp_series_entry (chg v u A) i j)
  refine ((exp_series_entry A i j).mul_left (Complex.exp (u*↑(v i-v j)))).congr_fun fun k => ?_
  rw [← chg_pow, chg,of_apply,Complex.real_smul,Complex.real_smul]
  ring

section Physical

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def q (P : Type) (k : Option ℕ) (f : Site n → ℝ) : States P n k → ℝ :=
  fun s => charge (field f) s.val

theorem chg_gen (f : Site n → ℝ) (w a b : LinkField n)
    (h : ∀ e, w e ≠ 0 → b e = a e + u * (↑(f (tip e) - f e.1) : ℂ)) :
    chg (q P k f) u (gen (localGen c k β n) (edgeGen c k β) w a) =
      gen (localGen c k β n) (edgeGen c k β) w b := by
  have hs : Shift (q P k f) (localGen c k β n) 0 :=
    ((Shift.sum (d := univ) (fun x _ => onsite_shift c f x)).block k).smul _
  rw [gen, gen, chg_add, chg_sum,hs.chg_eq,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    one_smul]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  have ht : Shift (q P k f) (edgeGen c k β e) (f (tip e) - f e.1) :=
    ((transfer_shift c f e).block k).smul _
  by_cases hw : w e = 0
  · ext; simp [hw,chg]
  · rw [chg_add,chg_smul,chg_smul,ht.chg_eq,ht.transpose.chg_eq,smul_smul,smul_smul,h e hw,
      neg_add,Complex.exp_add,Complex.exp_add,Complex.ofReal_neg,mul_neg,
      mul_assoc,mul_assoc]

theorem chg_partition (f : Site n → ℝ) (w a b : LinkField n)
    (h : ∀ e, w e ≠ 0 → b e = a e + u * (↑(f (tip e) - f e.1) : ℂ)) :
    linkTrace (localGen c k β n) (edgeGen c k β) 1 w b =
      linkTrace (localGen c k β n) (edgeGen c k β) 1 w a := by
  simp only [linkTrace, liftR_one, mul_one, ← chg_gen u c k β f w a b h,
    ← chg_exp, chg_trace]

theorem trace_zero_disconnected (p r : Fin 4 → P) {x y : Site n} (s : Finset (Bond n))
    (a : LinkField n) (h : ¬Net.Walk s x y) :
    linkTrace (localGen c k β n) (edgeGen c k β) (block k (observable p r x y)) (mask s) a = 0 := by
  obtain ⟨f,hx,hy,hf⟩ := Net.separate h
  have he := chg_gen 1 c k β f (mask s) a a (by
    intro e hw
    have hs : e ∈ s := by by_contra hh; simp [mask,hh] at hw
    simp [hf e hs])
  have ho : Shift (q P k f) (block k (observable p r x y)) 2 := by
    have hs := ((pair_shift f p x).mul (pair_shift f r y).transpose).block k
    rw [hx, hy, mul_one, mul_zero,neg_zero,add_zero] at hs
    exact hs
  let M := gen (localGen c k β n) (edgeGen c k β) (mask s) a
  let B := block k (observable p r x y)
  have ht := chg_trace (q P k f) 1 (exp M * liftR B)
  unfold M B at ht
  rw [chg_mul,chg_exp,he,ho.chg_eq,Matrix.mul_smul,trace_smul,smul_eq_mul,one_mul] at ht
  have hn : Complex.exp (↑(2 : ℝ)) ≠ 1 := by
    rw [← Complex.ofReal_exp,← Complex.ofReal_one, Ne,Complex.ofReal_inj]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))
  exact (mul_eq_zero.mp (show (Complex.exp (↑(2 : ℝ)) - 1) *
    linkTrace (localGen c k β n) (edgeGen c k β) (block k (observable p r x y)) (mask s) a = 0 by
      rw [sub_mul, one_mul,linkTrace,ht,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end Physical
end Plaquette
