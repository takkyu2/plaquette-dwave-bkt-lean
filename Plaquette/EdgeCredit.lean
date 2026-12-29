module

public import Plaquette.RemainHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Exact compensation of real exponential growth before, during and after a coarse-graining step. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def unspent (C : Op n) (I : Flow n) := I - rot (C *ᵥ curl I)
def balance (C : Op n) (I J : Flow n) := edge I (unspent C J)
def credit (C : Op n) (I : Flow n) := Real.exp (balance C I I /2)

theorem balance_eq (C : Op n) (I J : Flow n) :
    balance C I J = edge I J - bil C (curl I) (curl J) := by
  rw [balance,unspent,edge_sub,edge_comm I (rot _),rot_adj,dotProduct_comm _ (curl I),bil]

theorem balance_symm {C : Op n} (hc : C.IsSymm) (I J : Flow n) :
    balance C I J = balance C J I := by
  rw [balance_eq,edge_comm,bil_symm hc,balance_eq]

theorem balance_total (j : ℕ) (I : Flow n) :
    balance (reg n j) I I = cost (free I) + bil (stock n j) (curl I) (curl I) := by
  rw [balance_eq,stock,bil_diff,project_cost,Jacobi.q,cost,bil,bil]
  ring

theorem balance_nonneg (j : ℕ) (I : Flow n) : 0 ≤ balance (reg n j) I I := by
  rw [balance_total]
  exact add_nonneg (edge_nonneg _) (stock_nonneg _ (centered_curl I))

theorem credit_pos (C : Op n) (I : Flow n) : 0 < credit C I := Real.exp_pos _

theorem credit_one (j : ℕ) (I : Flow n) : 1 ≤ credit (reg n j) I :=
  Real.one_le_exp_iff.mpr (div_nonneg (balance_nonneg j I) (by norm_num))

theorem heat_credit (C D : Op n) (I : Flow n) (η : Face n) :
    ‖heat (D-C) (curl I) η‖ * credit D I =
      credit C I * Real.exp (-bil (D-C) η η/2) := by
  rw [heat_norm,credit,credit,balance_eq,balance_eq,bil_diff,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem heat_start (D : Op n) (I : Flow n) (η : Face n) :
    Real.exp (-cost I /2) * ‖heat D (curl I) η‖ * credit D I =
      Real.exp (-bil D η η/2) := by
  rw [heat_norm,credit,balance_eq,cost,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem advance (j k : ℕ) (I : Flow n) (η : Face n) :
    ‖heat (part n j k) (curl I) η‖ * credit (reg n k) I =
      credit (reg n j) I * Real.exp (-bil (part n j k) η η /2) :=
  heat_credit ..

theorem advance_le {j k : ℕ} (h : j ≤ k) (I : Flow n) (η : Face n) :
    ‖heat (part n j k) (curl I) η‖ * credit (reg n k) I ≤ credit (reg n j) I := by
  rw [advance]
  exact mul_le_of_le_one_right (credit_pos ..).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (part_nonneg h η)) (by norm_num)))

theorem heat_end (j : ℕ) (I : Flow n) {η : Face n} (h : ∑ x, η x = 0) :
    ‖heat (stock n j) (curl I) η‖ ≤ credit (reg n j) I := by
  rw [heat_norm,credit,balance_total,Real.exp_le_exp]
  linarith only [stock_nonneg j h,show 0 ≤ cost (free I) from edge_nonneg _]

theorem curl_add (I J : Flow n) : curl (I+J) = curl I + curl J := by
  simp only [curl,Pi.add_apply,mulVec_add]
  abel

theorem unspent_add (C : Op n) (I J : Flow n) :
    unspent C (I+J) = unspent C I + unspent C J := by
  simp only [unspent,curl_add,mulVec_add,rot_add]
  abel

theorem credit_split {C : Op n} (h : C.IsSymm) {I J : Flow n} (hc : balance C I J = 0) :
    credit C (I+J) = credit C I * credit C J := by
  have he : balance C (I+J) (I+J) = balance C I I + balance C J J := by
    have hd := (balance_symm h J I).trans hc
    unfold balance at *
    rw [unspent_add,edge_add,add_edge,add_edge,hc,hd,add_zero,zero_add]
  rw [credit,credit,credit,he,add_div,Real.exp_add]

end Height
end Plaquette
