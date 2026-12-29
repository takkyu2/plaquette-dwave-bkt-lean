module

public import Plaquette.BrookTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact finite Fourier projection in the electron number. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

theorem frequency (j k : ℕ) :
    pool (fun t => spin k t * Complex.exp (angle t * j)) Real.pi =
      if j = k then ((2*Real.pi:ℝ):ℂ) else 0 := by
  have he : (fun t => spin k t * Complex.exp (angle t * j)) =
      fun t : ℝ => Complex.exp (((j:ℂ)-k)*Complex.I*t) := by
    funext t
    rw [spin,← Complex.exp_add,angle]
    congr 1
    ring
  rw [he,pool]
  by_cases hj : j = k
  · subst j
    simp [intervalIntegral.integral_const,Complex.real_smul]
    ring
  have hn : ((j:ℂ)-k)*Complex.I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hj)) Complex.I_ne_zero
  rw [ite_eq_right hj,integral_exp_mul_complex hn]
  have hh : Complex.exp (((j:ℂ)-k)*Complex.I*Real.pi) =
      Complex.exp (((j:ℂ)-k)*Complex.I*((-Real.pi:ℝ):ℂ)) := by
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨(j:ℤ)-k,?_⟩
    push_cast
    ring
  rw [hh,sub_self,zero_div]

theorem extract (v : ℕ → ℝ) (s : Finset ℕ) (hk : k ∈ s) :
    pool (wave (fun z => ∑ j ∈ s, Complex.exp (z*j)*(v j:ℂ)) k) Real.pi =
      ((2*Real.pi:ℝ):ℂ)*v k := by
  let a := fun j : ℕ => fun t : ℝ => spin k t * Complex.exp (angle t * j) * (v j:ℂ)
  have he : wave (fun z => ∑ j ∈ s, Complex.exp (z*j)*(v j:ℂ)) k =
      fun t => ∑ j ∈ s, a j t := by
    funext t
    simp only [wave,mul_sum,a,mul_assoc]
  rw [he,pool,intervalIntegral.integral_finsetSum (f:=a)
    (fun j _ => (show Continuous (a j) by unfold a spin angle;fun_prop).intervalIntegrable _ _)]
  have hh (j : ℕ) : (∫ t in -Real.pi..Real.pi, a j t) =
      (if j=k then ((2*Real.pi:ℝ):ℂ) else 0)*(v j:ℂ) := by
    unfold a
    rw [intervalIntegral.integral_mul_const,← frequency]
    rfl
  rw [sum_congr rfl (fun j _ => hh j)]
  simp [ite_mul,hk]

end Brook
end Plaquette
