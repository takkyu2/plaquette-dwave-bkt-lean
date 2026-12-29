module

public import Plaquette.PrismShift
public import Plaquette.PrismReal
public import Plaquette.SevenLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A bound for the error in a shifted solve, with both the energy and
the original Hamiltonian allowed to vary. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def energy (H : Op Orb) (E : ℝ) : Op Orb := H - E • (1:Op Orb)

theorem clean_of {H : Op Orb} {x y : Vec} {E : ℝ} (u : Verified H x y E) :
    Clean (energy H E) where
  symm := by rw [IsSymm,energy,transpose_sub,u.symm.eq,transpose_smul,transpose_one]
  psd v := by
    rw [energy,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have g : 0 ≤ v ⬝ᵥ v - (x ⬝ᵥ v)^2 - (y ⬝ᵥ v)^2 := by
      have p := quad_self (v - (x ⬝ᵥ v) • x - (y ⬝ᵥ v) • y)
      simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
        smul_eq_mul,u.six.unit,u.eight.unit,
        charge_orth u.six.charge u.eight.charge (by norm_num),
        charge_orth u.eight.charge u.six.charge (by norm_num),
        dotProduct_comm v x,dotProduct_comm v y] at p
      linarith only [p]
    linarith only [u.toCouple.full v,g]

def ket (x y : Vec) (m : Mark) : Vec :=
  (ray m).mat *ᵥ (if m.2 = 2 then y else x)

variable {U d μ t α E : ℝ} {x y : Vec} (p : Region U d μ t α)
    (u : Verified (h U d μ t α) x y E) (m : Mark)

include u
theorem ket_size : Size (ket x y m) 2 := by
  have g : Size (if m.2 = 2 then y else x) 1 := by
    rw [Size]; split <;> simp [u.eight.unit,u.six.unit]
  simpa only [mul_one,ket] using g.act (ray_bound m) (by norm_num)

theorem column_close : Size (source m - ket x y m) (1/10^6) := by
  have g : Size (state Trial.sample (src m) - (if m.2 = 2 then y else x)) (5/10^7) := by
    rw [src]
    split
    · exact u.close8.close
    · exact u.close6.close
  rw [source,ket,← mulVec_sub]
  exact (g.act (ray_bound m) (by norm_num)).mono (by norm_num) (by norm_num)

variable (w : Packet) (b : Bool) (g : Covers (window w) 0 16384)
include p g
theorem solve_error :
    Size (raise (energy (h U d μ t α) E) (pole b) *ᵥ guess w m b - target w m b)
      (4/10^6) := by
  let v := guess w m b
  have hq : Size v 12800 := cap_guess w m b g
  have bd := hq.act p.change (by norm_num)
  have c : Size ((star-E) • v) (2/10^10 * 12800) := by
    have y : (star-E)^2 ≤ (2/10^10)^2 := by
      rw [← sq_abs,abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) u.close6.energy _
    unfold Size
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq,mul_pow]
    exact mul_le_mul y hq (quad_self _) (sq_nonneg _)
  have r := (bd.add c (by norm_num) (by norm_num)).add
    (cap_eqn w m b g) (by norm_num) (by norm_num)
  rw [show raise (energy (h U d μ t α) E) (pole b) *ᵥ guess w m b - target w m b =
      ((h U d μ t α - core) *ᵥ v + (star-E) • v) + eqn w m b by
    unfold v eqn raise energy
    simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec]
    module]
  exact r.mono (by norm_num) (by norm_num)

end Prism

end Seven
end Plaquette
