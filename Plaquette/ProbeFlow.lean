module

public import Plaquette.FilterComm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Local real test currents. A divergence correction preserves curl and produces an exact smoothed residual. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def probe (j : ℕ) (b : Flow n) := b - slope (reg n j *ᵥ net b)
def softened (j : ℕ) (b : Flow n) : Flow n := fun i => smooth n j *ᵥ b i

theorem curl_probe (j : ℕ) (b : Flow n) : curl (probe j b) = curl b := by
  rw [probe,curl_sub,curl_slope,sub_zero]

theorem probe_mass (j : ℕ) (b : Flow n) (i : Bool) :
    component (probe j b) i = component b i := by
  rw [probe,component_sub,slope_mass,sub_zero]

theorem probe_support {X : Label n} {a : ℕ} {b : Flow n} (h : Reaches X a b) (j : ℕ) :
    Reaches X (a+1+12*spanR j+1) (probe j b) := by
  have neg {f : Face n} {d : ℕ} (hf : Lives X d f) : Lives X d (-f) := by
    simpa using hf.smul (-1)
  have he : Lives X (a+1) (net b) := by
    rw [net,Fintype.sum_bool]
    exact neg (((h _).act (local_back ..)).add ((h _).act (local_back ..)))
  intro i
  exact ((h i).mono (by omega) (Finset.Subset.refl _)).sub
    (neg ((he.act (reg_local _ j)).act (local_along _ i)))

theorem commute_lap (p : ℝ → ℝ) (f : Face n) :
    lap n *ᵥ (kernel n p *ᵥ f) = kernel n p *ᵥ (lap n *ᵥ f) := by
  rw [mulVec_mulVec,mulVec_mulVec,(multiplier_comm (Commute.refl (lap n)) p).eq]

theorem unspent_probe (j : ℕ) (b : Flow n) :
    unspent (reg n j) (probe j b) = softened j b := by
  rw [unspent,curl_probe,probe]
  funext i
  simp only [Pi.sub_apply,softened,← reg_id,sub_mulVec,one_mulVec,← mulVec_mulVec,reg,
    commute_lap,lap_decomp b i,slope,rot]
  cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false,
    mulVec_add,mulVec_neg,filter_along,filter_back] <;> abel

theorem net_soft (j : ℕ) (b : Flow n) :
    net (softened j b) = smooth n j *ᵥ net b := by
  simp only [net,Fintype.sum_bool,softened,smooth,mulVec_neg,mulVec_add,filter_back]

theorem loss_nonnegative (j : ℕ) (x : Face n) :
    0 ≤ (reg n j *ᵥ x) ⬝ᵥ (smooth n j *ᵥ x) := by
  rw [coeff_dot,reg,smooth]
  refine sum_nonneg fun i _ => ?_
  rw [coeff_at,coeff_at,mul_mul_mul_comm,← sq]
  exact mul_nonneg
    (mul_nonneg (le_trans (by norm_num) (reg_start (level_band i) _))
      (reg_strict (level_band i) _).1.le) (sq_nonneg _)

theorem probe_cost (j : ℕ) (b : Flow n) :
    balance (reg n j) (probe j b) (probe j b) ≤ edge b (softened j b) := by
  rw [balance,unspent_probe,probe,sub_edge,net_adj,net_soft]
  exact sub_le_self _ (loss_nonnegative ..)

end Height
end Plaquette
