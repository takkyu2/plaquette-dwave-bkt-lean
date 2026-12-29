module

public import Plaquette.CellPole
public import Plaquette.Correlation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A dynamic estimate at the g² scale in the 3D 64-square crystal and in the
corresponding two-dimensional lattice. All errors are uniform in the box. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70)

def localTest (g : ℝ) (x : Grid n d) : Sq (bulk n d) :=
  (1/64:ℝ) • (network hd hn).probe (inside64 x) g

theorem localTest_tr (g : ℝ) (x : Grid n d) :
    (localTest hd hn g x)ᵀ = localTest hd hn g x := by
  rw [localTest,transpose_smul,Net.probe_sym]

theorem pole_moment (x : Grid n d) :
    (1/64:ℝ) • (network hd hn).pole (inside64 x) = moment x := by
  rw [pole_eq]; rfl

theorem moment_norm (x : Grid n d) : ‖moment x‖ ≤ 1/2 := by
  rw [moment,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/64)]
  exact (mul_le_mul_of_nonneg_left (sum_norm (fun i =>
    (sheet (atCell 64 x i)).x_norm (negative x))) (by norm_num)).trans (by norm_num)

variable {g β : ℝ}

theorem test_norm (hg : 0 ≤ g) (x : Grid n d) :
    ‖localTest hd hn g x - moment x‖ ≤ 70000*g := by
  rw [← pole_moment hd hn x,localTest,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/64)]
  linarith only [(network hd hn).probe_difference (inside64_card x).le hg]

theorem double_generator (g : ℝ) (x : Grid n d) :
    double (generator n d 64 g) (localTest hd hn g x) =
      (1/4096:ℝ) • double ((network hd hn).ham g) ((network hd hn).probe (inside64 x) g) := by
  have hid (B : Sq (bulk n d)) (r : ℝ) : lie (r • (1:Sq (bulk n d))) B = 0 :=
    lie_eq_zero ((Commute.one_left _).smul_left _)
  rw [generator,localTest,network_ham,double,double,lie_both,hid,add_zero,lie_scale,lie_smul,lie_smul,
    smul_smul,show (1/64:ℝ)*(1/64)=1/4096 by norm_num]

theorem test_price_dim (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid n d) :
    distribution n d 64 g β (double (generator n d 64 g) (localTest hd hn g x)) ≤
      g^2 * (158 * transverseCorr g β x x + (5246+7296*n)/4096) := by
  let G := network hd hn
  have he := (abs_le.mp (G.virial (G.law g β) hg.le hi (G.cold hg.le hb hc)
    (inside64_card x).le)).2
  have hu := full_fee G (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) g β x
  rw [double_generator,transverseCorr,← pole_moment hd hn,← actual hd hn,Matrix.smul_mul,
    Matrix.mul_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  unfold G at he hu
  linarith only [he,mul_le_mul_of_nonneg_left hu (sq_nonneg g),sq_nonneg g]

theorem test_price (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid n d) :
    distribution n d 64 g β (double (generator n d 64 g) (localTest hd hn g x)) ≤
      g^2 * (158 * transverseCorr g β x x + 6.625) := by
  have hh : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
  linarith only [test_price_dim hd hn hg hi hb hc x,
    mul_le_mul_of_nonneg_left hh (sq_nonneg g),sq_nonneg g]

end Crystal
end Plaquette
