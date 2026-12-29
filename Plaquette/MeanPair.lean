module

public import Plaquette.TwoClock
public import Plaquette.Actual
public import Plaquette.TimeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Averages of the two-point function are independent of the scalar energy offset. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Surface

theorem heat_plus_one (H : Sq κ) (c t : ℝ) :
    heat (H + c • 1) t = Real.exp (-t*c) • heat H t := by
  rw [heat,smul_add,smul_smul,Matrix.exp_add_of_commute _ _
    ((Commute.one_right _).smul_right _),Crystal.exp_scalar,Matrix.mul_smul,mul_one,heat]

theorem pair_plus_one (H : Sq κ) (c β t : ℝ) (X Y : Sq κ) :
    pair (H + c • 1) β t X Y = pair H β t X Y := by
  simp only [pair,partition,heat_plus_one,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    trace_smul,smul_eq_mul,← Real.exp_add]
  rw [show -t*c + -(β-t)*c = -β*c by ring]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem timePair_plus (H : Sq κ) (c β : ℝ) (N : ℕ) (X Y : Sq κ) :
    timePair (H + c • 1) β N X Y = timePair H β N X Y := by
  simp only [timePair,timeMean,pair_plus_one]

variable {N : ℕ}

theorem mean_const (hN : 0 < N) (c : ℝ) :
    timeMean N (fun _ _ => c) = c := by
  rw [timeMean]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp

theorem mean_mono (F G : Fin N → Fin N → ℝ) (h : ∀ i j, F i j ≤ G i j) :
    timeMean N F ≤ timeMean N G :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)
    (sq_nonneg _)

theorem mean_affine (hN : 0 < N) {a c : ℝ} (hc : 0 ≤ c)
    (F : Fin N → Fin N → ℝ) (h : ∀ i j, a - lag i j / 2 * c ≤ F i j) :
    a - 80*N/6*c ≤ timeMean N F := by
  refine le_trans ?_ (mean_mono _ _ h)
  simp only [timeMean,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,lag_cost,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hc]

theorem mean_stable (hN : 0 < N) (F G : Fin N → Fin N → ℝ)
    {a : ℝ} (h : ∀ i j, |F i j - G i j| ≤ a) :
    |timeMean N F - timeMean N G| ≤ a := by
  have he : timeMean N F - timeMean N G = timeMean N (fun i j => F i j - G i j) := by
    simp only [timeMean,sum_sub_distrib,sub_div]
  rw [he,abs_le]
  exact ⟨(mean_const hN (-a)).symm.le.trans
    (mean_mono _ _ fun i j => (abs_le.mp (h i j)).1),
    (mean_mono _ _ fun i j => (abs_le.mp (h i j)).2).trans (mean_const hN a).le⟩

variable [Nonempty κ] {H X : Sq κ} {β : ℝ}

theorem mean_max (h : H.IsSymm) (hN : 0 < N) (hb : 80*N ≤ β) (hx : Xᵀ = X) :
    timePair H β N X X ≤ state H β (X*X) :=
  (mean_mono _ (fun _ _ => state H β (X*X)) (fun i j =>
    time_upper h (lag_pos i j) ((lag_lt i j).le.trans hb) hx)).trans_eq (mean_const hN _)

theorem mean_min (h : H.IsSymm) (hN : 0 < N) (hb : 0 < β) (hx : Xᵀ = X) :
    state H β (X*X) - 80*N/6*state H β (double H X) ≤ timePair H β N X X :=
  mean_affine hN (positive_double h hb hx) _ (fun i j =>
    sub_le_comm.mp (loss h hx β (lag i j)))


end Time

end Lattice
end Plaquette
