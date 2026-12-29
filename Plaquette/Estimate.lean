module

public import Plaquette.Model
public import Plaquette.Gauge
public import Plaquette.Radial
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Control of the even part of the rotated electronic Hamiltonian. -/

@[expose] public section
noncomputable section

open Matrix Finset NormedSpace

namespace Plaquette

theorem both_symm {ι : Type} (A : Op ι) : (both A).IsSymm := by
  rw [IsSymm, both, transpose_add, transpose_transpose, add_comm]

theorem symm_sum {ι α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ)
    (h : ∀ a, (f a).IsSymm) : (∑ a ∈ s, f a).IsSymm := by
  rw [IsSymm, transpose_sum]
  exact sum_congr rfl (fun a _ => (h a).eq)

theorem Shift.both {ι : Type} {v : Fock ι → ℝ} {A : Op ι}
    (h : Shift v A 0) : Shift v (both A) 0 :=
  h.add (by simpa only [neg_zero] using h.transpose)

variable {P I E : Type} {n : ℕ} [Fintype P] [DecidableEq P]

theorem siteTerm_symm (U V : ℝ) (x : Site n) (j : P) : (siteTerm U V x j).IsSymm := by
  simp only [siteTerm, IsSymm, number, diagonal_mul_diagonal, transpose_add, transpose_smul,
    diagonal_transpose]

def field (f : Site n → ℝ) (i : Mode n P) : ℝ := f i.1

theorem siteTerm_shift (f : Site n → ℝ) (U V : ℝ) (x : Site n) (j : P) :
    Shift (charge (field f)) (siteTerm U V x j) 0 := by
  let hu := number_shift (field (P := P) f) (x,j,false)
  let hd := number_shift (field (P := P) f) (x,j,true)
  exact (Shift.smul (by simpa only [add_zero] using hu.mul hd) U).add ((hu.add hd).smul V)

theorem move_shift (f : Site n → ℝ) (x y : Site n) (l : Link P) :
    Shift (charge (field f)) (move x y l) (f y - f x) :=
  Shift.smul (Shift.sum fun s _ => hop_shift order (field f) (y,l.2.1,s) (x,l.1,s)) _

theorem move_bound (x y : Site n) (l : Link P) :
    Bound (move x y l) (2 * |l.2.2|) := by
  simpa only [move, abs_neg, Fintype.card_bool, Nat.cast_ofNat, mul_one, one_mul, mul_comm] using
    (Bound.sum_const (fun s : Bool => hop_bound order (y,l.2.1,s) (x,l.1,s))).smul (-l.2.2)

theorem pair_shift (f : Site n → ℝ) (u : Fin 4 → P) (x : Site n) :
    Shift (charge (field f)) (pair u x) (2 * f x) := D_shift _ (fun _ _ => rfl)

theorem observable_bound (u w : Fin 4 → P) (x y : Site n) :
    Bound (observable u w x y) 1 := (D_bound _ _).mul_one (D_bound _ _).transpose

variable [Fintype I] [Fintype E] (c : Cell P I E)

theorem H_symm (n : ℕ) : (H c n).IsSymm := by
  refine IsSymm.add (symm_sum _ _ (fun x => ?_)) (symm_sum _ _ (fun _ => both_symm _))
  exact IsSymm.add (symm_sum _ _ (fun _ => siteTerm_symm _ _ _ _))
    (symm_sum _ _ (fun _ => both_symm _))

theorem block_symm {ι : Type} [DecidableEq ι] {A : Op ι} (k : Option ℕ) (h : A.IsSymm) :
    (block k A).IsSymm := by
  rw [IsSymm, block, transpose_submatrix, h.eq]

theorem Z_pos {k : Option ℕ} (h : valid (Mode n P) k) (β : ℝ) : 0 < Z k (H c n) β := by
  let := sector_nonempty h
  exact exp_trace_pos ((block_symm _ (H_symm c n)).smul _)

omit [Fintype E] in
theorem onsite_shift (f : Site n → ℝ) (x : Site n) :
    Shift (charge (field f)) (onsite c x) 0 := by
  refine Shift.add (Shift.sum fun _ _ => siteTerm_shift f _ _ _ _) (Shift.sum fun i _ => ?_)
  exact Shift.both (by simpa using move_shift f x x (c.inner i))

omit [Fintype I] in
theorem transfer_shift (f : Site n → ℝ) (e : Bond n) :
    Shift (charge (field f)) (transfer c e) (f (tip e) - f e.1) :=
  Shift.sum fun _ _ => move_shift f _ _ _

omit [Fintype P] [DecidableEq P] [Fintype I] in
theorem budget_nonneg : 0 ≤ budget c := by unfold budget; positivity

omit [Fintype I] in
theorem transfer_bound (e : Bond n) : Bound (transfer c e) (2 * budget c) := by
  refine (Bound.sum (f := fun j => move e.1 (tip e) (c.outer e.2 j))
    (d := univ) (b := fun j => 2 * |(c.outer e.2 j).2.2|) (fun j _ => move_bound _ _ _)).mono ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (s := univ) (f := fun a : Bool => ∑ j, |(c.outer a j).2.2|)
      (by intros; positivity) (mem_univ e.2)) (by norm_num)

omit [Fintype I] in
theorem cost_bond (f : Site n → ℝ) (hf : ∀ a, |gradient f a| ≤ 1) (e : Bond n) :
    Bound (cost (charge (field f)) (both (transfer c e)))
      ((f (tip e) - f e.1)^2 * (4 * budget c)) := by
  have hb := (transfer_shift c f e).cost_bound (transfer_bound c e)
    (mul_nonneg (by norm_num) (budget_nonneg c)) (hf (e,false))
  rw [both, cost_add, cost_transpose]
  exact (hb.add hb.transpose).mono (by linarith)

theorem cost_H (f : Site n → ℝ) (hf : ∀ a, |gradient f a| ≤ 1) :
    Bound (cost (charge (field f)) (H c n)) (energy f * (4 * budget c)) := by
  have hs : Shift (charge (field f)) (∑ x, onsite c x) 0 :=
    Shift.sum fun x _ => onsite_shift c f x
  rw [H, cost_add, hs.cost_zero, zero_add, cost_sum]
  refine (Bound.sum (b := fun e : Bond n => (f (tip e) - f e.1)^2 * (4 * budget c))
    (fun e _ => cost_bond c f hf e)).mono ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (budget_nonneg c))
  rw [energy, Fintype.sum_prod_type (fun a : Arc n => gradient f a ^ 2)]
  exact sum_le_sum fun e _ =>
    single_le_sum (f := fun b => gradient f (e,b)^2) (fun _ _ => sq_nonneg _) (mem_univ false)

theorem corr_gauge {k : Option ℕ} (hk : valid (Mode n P) k) {β : ℝ} (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x y : Site n) (f : Site n → ℝ) (hf : ∀ a, |gradient f a| ≤ 1) :
    |corr c k β u w x y| ≤
      Real.exp (energy f * (4 * β * budget c) - 2 * (f y - f x)) := by
  let := sector_nonempty hk
  let v : Sector (Mode n P) k → ℝ := fun s => charge (field f) s.val
  have hI := (observable_bound u w x y).restrict (e := (Subtype.val : Sector (Mode n P) k → _))
    Subtype.val_injective
  have hS := ((pair_shift f u x).mul (pair_shift f w y).transpose).block k
  have hB := ((cost_H c f hf).restrict (e := (Subtype.val : Sector (Mode n P) k → _))
    Subtype.val_injective).smul (-β)
  have hC : Bound (cost v ((-β) • block k (H c n))) (energy f * (4 * β * budget c)) := by
    rw [cost_smul]
    exact hB.mono (by rw [abs_neg, abs_of_nonneg hβ]; exact le_of_eq (by ring))
  rw [show energy f * (4 * β * budget c) - 2 * (f y - f x) =
    energy f * (4 * β * budget c) + (2 * f x + -(2 * f y)) by ring]
  exact gauge_estimate ((block_symm _ (H_symm c n)).smul (-β)) hI hS hC

end Plaquette
