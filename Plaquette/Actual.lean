module

public import Plaquette.SiteHam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass the uniform energy comparison and the local probability
bound to the real microscopic Gibbs matrix. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


theorem exp_scalar {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℝ) :
    exp (a • (1 : Sq ι)) = Real.exp a • (1 : Sq ι) := by
  have he (b : ℝ) : b • (1 : Sq ι) = diagonal (fun _ => b) := by
    ext i j; by_cases h : i=j <;> simp [h]
  rw [he,he,Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Real.exp_eq_exp_ℝ]
  exact map_exp (Pi.evalRingHom (fun _ : ι => ℝ) i) (continuous_apply i) _

theorem avg_const {ι : Type} [Fintype ι] [DecidableEq ι] (X : Sq ι) (c : ℝ) :
    Gibbs.avg (X + c • 1) = Gibbs.avg X := by
  apply LinearMap.ext
  intro A
  change (exp (X + c • 1) * A).trace / (exp (X + c • 1)).trace = (exp X * A).trace / (exp X).trace
  rw [Matrix.exp_add_of_commute X _ ((Commute.one_right _).smul_right c),exp_scalar,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos c).ne'

def generator (n d M : ℕ) (g : ℝ) := plain (squares M tuned g) g n d

def distribution (n d M : ℕ) (g β : ℝ) := Gibbs.avg ((-β) • generator n d M g)

theorem dimension (n d M : ℕ) :
    (Fintype.card (Fock (Full n d M)) : ℝ) ≤ Real.exp (8*Fintype.card (Piece n d M)) := by
  have he : (8:ℝ)*Fintype.card (Piece n d M) = (Fintype.card (Full n d M) : ℝ)*1 := by
    simp only [Full,Modes,Tile,Piece,Fintype.card_prod,Orb,Fintype.card_fin]
    push_cast; ring
  rw [he,Real.exp_nat_mul,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

variable (hd : 0 < d) (hn : M + 2*n ≤ 70)

theorem actual (g β : ℝ) : (network hd hn).avg g β = distribution n d M g β := by
  rw [Net.avg,network_ham,smul_add,smul_smul,avg_const]
  rfl

include hd hn in
theorem excitation {g β : ℝ} (hg : 0 ≤ g) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
    (i : Piece n d M) :
    distribution n d M g β (sheet i).Q ≤ (200000*g)^2 := by
  rw [← actual hd hn]
  exact (network hd hn).cold hg hb hc i

theorem comparison {g β : ℝ} (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) :
    β*g^2 * ((∑ e, (network hd hn).trialGain e) -
      distribution n d M g β (network hd hn).gain) ≤
      8 * Fintype.card (Piece n d M) + β*g^2 * (0.001*Fintype.card (Piece n d M)) := by
  rw [← actual hd hn]
  exact (network hd hn).trial_energy (dimension _ _ _) hg hi hb hc

end Crystal
end Plaquette
