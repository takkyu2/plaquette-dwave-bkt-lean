module

public import Plaquette.CircSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Modified Bessel coefficients defined by the two Poisson series, including all angular currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

def wave (z : ℂ) := (Complex.exp z + Complex.exp (-z))/2
def lamp (x : ℝ) (z : ℂ) := Complex.exp (x * wave z)

def atom (x : ℝ) (n : ℕ) := (n.factorial:ℝ)⁻¹ * (x/2)^n
def charge (p : ℕ × ℕ) : ℤ := p.1 - (p.2:ℤ)
def entry (x : ℝ) (p : ℕ × ℕ) := atom x p.1 * atom x p.2
def I (x : ℝ) (k : ℤ) := ∑' p : {p : ℕ × ℕ // charge p = k}, entry x p.val
def ratio (x : ℝ) (k : ℤ) := I x k / I x 0

theorem atom_sum (x : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => Complex.exp (n*z) * (atom x n:ℂ))
      (Complex.exp (x/2*Complex.exp z)) := by
  have hh := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) ((x:ℂ)/2 * Complex.exp z)
  rw [← Complex.exp_eq_exp_ℂ] at hh
  refine hh.congr_fun fun n => ?_
  simp [atom,Complex.exp_nat_mul,mul_pow]
  ring

theorem entry_sum (x : ℝ) (z : ℂ) :
    HasSum (fun p => Complex.exp (z * charge p) * (entry x p:ℂ)) (lamp x z) := by
  have hh := atom_sum x z
  have hk := atom_sum x (-z)
  rw [lamp,wave,show (x:ℂ)*((Complex.exp z + Complex.exp (-z))/2) =
    x/2 * Complex.exp z + x/2 * Complex.exp (-z) by ring,Complex.exp_add]
  refine (hh.mul hk (summable_mul_of_summable_norm hh.summable.norm hk.summable.norm)).congr_fun
    fun p => ?_
  simp only [charge,Int.cast_sub,Int.cast_natCast,entry,Complex.ofReal_mul]
  rw [show z*((p.1:ℂ)-p.2) = p.1*z+p.2*(-z) by ring,Complex.exp_add]
  ring

theorem lamp_four (x : ℝ) : Four (lamp x) (I x) := by
  intro z
  simpa only [grouped,I,Complex.ofReal_tsum] using
    combine_mul charge (fun p => (entry x p:ℂ)) (fun k => Complex.exp (z*k)) (entry_sum x z)

theorem symmetric (x : ℝ) (i : ℤ) : I x (-i) = I x i :=
  (lamp_four x).symmetric (fun z => by simp [lamp,wave,add_comm]) i

theorem entry_pos (hx : 0 ≤ x) (p : ℕ × ℕ) : 0 ≤ entry x p := by
  unfold entry atom;positivity

theorem nonneg (hx : 0 ≤ x) (k : ℤ) : 0 ≤ I x k := tsum_nonneg fun _ => entry_pos hx _

theorem diagonal (hx : 0 ≤ x) (n : ℕ) : atom x n ^ 2 ≤ I x 0 := by
  have hh : Summable (fun p => entry x p) := by
    have h : Summable (fun p => (↑(entry x p):ℂ)) := by simpa using (entry_sum x 0).summable
    exact Complex.summable_ofReal.mp h
  rw [sq]
  exact (hh.subtype (fun p => charge p = 0)).le_tsum ⟨(n,n),by simp [charge]⟩
    (fun _ _ => entry_pos hx _)

theorem center (hx : 0 ≤ x) : 1 ≤ I x 0 := by simpa [atom] using diagonal hx 0

theorem center_sq (hx : 0 ≤ x) : x^2/4 ≤ I x 0 := by
  have h := diagonal hx 1
  simp [atom] at h
  linarith

theorem center_pos (hx : 0 ≤ x) : 0 < I x 0 := zero_lt_one.trans_le (center hx)

end Circle
end Plaquette
